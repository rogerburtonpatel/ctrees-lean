/- SPDX-License-Identifier: MIT -/
import CTree.Eq.SBisim

section
namespace CTree

section Helpers
open Coinduction CTree
open ITree (Effect)
universe u
variable {E B : Effect.{u}} {X : Type u}

theorem BindClos.refl {R : Rel (CTree E B X) (CTree E B X)} (a : CTree E B X) : BindClos R a a :=
  ⟨PUnit.{u + 1}, .ret ⟨⟩, fun _ => a, fun _ => a, fun _ => .inr (equ_refl a),
    by simp only [ret_eq_pure, pure_bind'], by simp only [ret_eq_pure, pure_bind']⟩

theorem BindClos.guard {R : Rel (CTree E B X) (CTree E B X)} {a b : CTree E B X} (h : R a b) :
    BindClos R a.guard b.guard :=
  ⟨PUnit.{u + 1}, .guard (pure ⟨⟩), fun _ => a, fun _ => b, fun _ => .inl h,
    by simp only [guard_bind, pure_bind'], by simp only [guard_bind, pure_bind']⟩

end Helpers

section Translate
open Coinduction CTree
open ITree (Effect)
universe u
variable {E F B : Effect.{u}} {X Y I : Type u}

def translateStep (h : (e : E.I) → (f : F.I) × (F.O f → E.O e)) (t : CTree E B X) :
    CTreeF F B X (CTree E B X) :=
  match t.observe with
  | .ret x => .ret x
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis e k => .vis (h e).1 fun x => k ((h e).2 x)
  | .br c k => .br c k

def translate {X : Type u} (h : (e : E.I) → (f : F.I) × (F.O f → E.O e)) :
    CTree E B X → CTree F B X :=
  corec (translateStep h)

variable (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e))

theorem observe_translate (t : CTree E B X) :
    (translate f t).observe = match t.observe with
      | .ret x => .ret x
      | .stuck => .stuck
      | .step t => .step (translate f t)
      | .guard t => .guard (translate f t)
      | .vis e k => .vis (f e).1 fun x => translate f (k ((f e).2 x))
      | .br c k => .br c fun x => translate f (k x) := by
  unfold translate
  rw [observe_corec]
  unfold translateStep
  cases t.observe <;> rfl

@[simp] theorem translate_ret (x : X) : translate f (pure x : CTree E B X) = pure x :=
  ext_observe (by simp only [observe_translate, observe_pure])
@[simp] theorem translate_stuck : translate f (.stuck : CTree E B X) = .stuck :=
  ext_observe (by rw [observe_translate, observe_stuck, observe_stuck])
@[simp] theorem translate_step (t : CTree E B X) : translate f t.step = (translate f t).step :=
  ext_observe (by rw [observe_translate, observe_step, observe_step])
@[simp] theorem translate_guard (t : CTree E B X) :
    translate f t.guard = (translate f t).guard :=
  ext_observe (by rw [observe_translate, observe_guard, observe_guard])
@[simp] theorem translate_vis (e : E.I) (k : E.O e → CTree E B X) :
    translate f (.vis e k) = .vis (f e).1 fun x => translate f (k ((f e).2 x)) :=
  ext_observe (by rw [observe_translate, observe_vis, observe_vis])
@[simp] theorem translate_br (c : B.I) (k : B.O c → CTree E B X) :
    translate f (.br c k) = .br c fun x => translate f (k x) :=
  ext_observe (by rw [observe_translate, observe_br, observe_br])

theorem translate_bind (t : CTree E B X) (k : X → CTree E B Y) :
    translate f (t >>= k) = translate f t >>= fun x => translate f (k x) :=
  bisim_upto_eq (fun a b => ∃ t, a = translate f (t >>= k) ∧ b = translate f t >>= fun x => translate f (k x))
    (by
      rintro _ _ ⟨t, rfl, rfl⟩
      rw [observe_bind, observe_translate, observe_translate, observe_bind]
      cases t.observe with
      | ret x =>
        simp only [CTreeF.bind]
        rw [observe_translate]
        exact CTreeF.rel_refl (fun _ => .inl rfl) _
      | stuck => exact .stuck
      | step t => exact .step (.inr ⟨t, rfl, rfl⟩)
      | guard t => exact .guard (.inr ⟨t, rfl, rfl⟩)
      | vis e g => exact .vis _ fun x => .inr ⟨g _, rfl, rfl⟩
      | br c g => exact .br c fun x => .inr ⟨g x, rfl, rfl⟩)
    ⟨t, rfl, rfl⟩

theorem translate_map (g : X → Y) (t : CTree E B X) :
    translate f (g <$> t) = g <$> translate f t := by
  rw [map_eq_bind_pure, translate_bind, map_eq_bind_pure]
  simp only [translate_ret]

theorem translate_equ {t u : CTree E B X} (h : t ≅ u) : translate f t ≅ translate f u := by
  let R (a b : CTree F B X) := ∃ t u : CTree E B X, t ≅ u ∧ a = translate f t ∧ b = translate f u
  have next {t u : CTree E B X} (h : t ≅ u) : R (translate f t) (translate f u) :=
    ⟨_, _, h, rfl, rfl⟩
  refine equ_coind R ?_ _ _ (next h)
  rintro _ _ ⟨t, u, h, rfl, rfl⟩
  rw [observe_translate, observe_translate]
  have ho := equ_unfold.1 h
  generalize t.observe = o, u.observe = p at ho ⊢
  cases ho with
  | ret => exact .ret _
  | stuck => exact .stuck
  | step h => exact .step (next h)
  | guard h => exact .guard (next h)
  | vis e h => exact .vis _ fun y => next (h ((f e).2 y))
  | br c h => exact .br c fun x => next (h x)

/-- How `translate f` relabels a transition (Rocq `translate_label`; a relation because a Lean
event morphism maps answers backwards, `F.O (f e).1 → E.O e`). -/
inductive TranslateLabel : Label E → Label F → Prop
  | tau : TranslateLabel .tau .tau
  | obs (e : E.I) (y : F.O (f e).1) : TranslateLabel (.obs e ((f e).2 y)) (.obs (f e).1 y)
  | val {Y : Type u} (x : Y) : TranslateLabel (.val x) (.val x)

theorem trans_translate {l : Label E} {l' : Label F} {t t' : CTree E B X}
    (hl : TranslateLabel f l l') (h : trans l t t') :
    trans l' (translate f t) (translate f t') := by
  unfold trans at *
  rw [observe_translate]
  generalize t.observe = o at h ⊢
  induction h generalizing l' with
  | br x _ ih => exact .br x (by rw [observe_translate]; exact ih hl)
  | guard _ ih => exact .guard (by rw [observe_translate]; exact ih hl)
  | step => cases hl; exact .step
  | obs x => cases hl with | obs e y => exact .obs y
  | val => cases hl; rw [translate_stuck]; exact .val

theorem trans_translate_inv {l' : Label F} {t : CTree E B X} {u' : CTree F B X}
    (h : trans l' (translate f t) u') :
    ∃ l t', TranslateLabel f l l' ∧ trans l t t' ∧ u' = translate f t' := by
  unfold trans at *
  generalize ht : (translate f t).observe = o at h
  induction h generalizing t <;> rw [observe_translate] at ht <;>
    cases he : t.observe <;> rw [he] at ht <;> cases ht
  case br.br ih =>
    obtain ⟨l, t', hl, ht', rfl⟩ := ih rfl
    exact ⟨l, t', hl, .br _ ht', rfl⟩
  case guard.guard ih =>
    obtain ⟨l, t', hl, ht', rfl⟩ := ih rfl
    exact ⟨l, t', hl, .guard ht', rfl⟩
  case step.step t => exact ⟨.tau, t, .tau, .step, rfl⟩
  case obs.vis e k y => exact ⟨_, _, .obs e y, .obs _, rfl⟩
  case val.ret x => exact ⟨.val x, .stuck, .val x, .val, (translate_stuck f).symm⟩

/-- `translate` preserves strong bisimulation (Rocq instance `translate_sbisim`). -/
theorem translate_sbisim {t u : CTree E B X} (h : t ~ u) : translate f t ~ translate f u := by
  revert t u
  coinduction R _ ih
  intro t u h
  constructor
  · intro l' a' ha
    obtain ⟨l, t', hl, ht', rfl⟩ := trans_translate_inv f ha
    obtain ⟨_, u', hu', htu', rfl⟩ := (sbisim_unfold.1 h).1 l t' ht'
    exact ⟨l', _, trans_translate f hl hu', ih htu', rfl⟩
  · intro l' b' hb
    obtain ⟨l, u', hl, hu', rfl⟩ := trans_translate_inv f hb
    obtain ⟨_, t', ht', htu', rfl⟩ := (sbisim_unfold.1 h).2 l u' hu'
    exact ⟨l', _, trans_translate f hl ht', ih htu', rfl⟩

end Translate

section interpWith
open Coinduction CTree
open ITree (Effect Subeffect)
universe u
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type u}
variable {A : E.I → Type u}

def interpBody (h : (e : E.I) → CTree F D (A e)) (dec : ∀ e, A e → E.O e) (t : CTree E C X) :
    CTree F D (CTree E C X ⊕ X) :=
  match t.observe with
  | .ret x => .ret (.inr x)
  | .stuck => .stuck
  | .step t => .step (.ret (.inl t))
  | .guard t => .ret (.inl t)
  | .vis e k => h e >>= fun a => .ret (.inl (k (dec e a)))
  | .br c k => .br' (B₁ := C) c fun x => .ret (.inl (k x))

def interpWith (h : (e : E.I) → CTree F D (A e)) (dec : ∀ e, A e → E.O e) {X : Type u}
    (t : CTree E C X) : CTree F D X :=
  CTree.iter t (interpBody h dec)

variable (h : (e : E.I) → CTree F D (A e)) (dec : ∀ e, A e → E.O e)

theorem interpWith_unfold (t : CTree E C X) :
    interpWith h dec t = interpBody h dec t >>= iterK (interpBody h dec) :=
  iter_eq t _

@[simp] theorem interpWith_ret (x : X) : interpWith h dec (pure x : CTree E C X) = pure x := by
  rw [interpWith_unfold]; simp only [interpBody, observe_pure, ret_eq_pure, pure_bind', iterK]
@[simp] theorem interpWith_stuck : interpWith h dec (.stuck : CTree E C X) = .stuck := by
  rw [interpWith_unfold]; simp only [interpBody, observe_stuck, stuck_bind]
@[simp] theorem interpWith_step (t : CTree E C X) :
    interpWith h dec t.step = .step (.guard (interpWith h dec t)) := by
  rw [interpWith_unfold]
  simp only [interpBody, observe_step, step_bind, ret_eq_pure, pure_bind', iterK]
  rfl
@[simp] theorem interpWith_guard (t : CTree E C X) : interpWith h dec t.guard = .guard (interpWith h dec t) := by
  rw [interpWith_unfold]
  simp only [interpBody, observe_guard, ret_eq_pure, pure_bind', iterK]
  rfl
@[simp] theorem interpWith_vis (e : E.I) (k : E.O e → CTree E C X) :
    interpWith h dec (.vis e k) = h e >>= fun x => .guard (interpWith h dec (k (dec e x))) := by
  rw [interpWith_unfold]
  simp only [interpBody, observe_vis, bind_assoc, ret_eq_pure, pure_bind', iterK]
  rfl
@[simp] theorem interpWith_br' (c : C.I) (k : C.O c → CTree E C X) :
    interpWith h dec (.br c k) = .br' c fun x => .guard (interpWith h dec (k x)) := by
  rw [interpWith_unfold]
  simp only [interpBody, observe_br, CTree.br', br_bind, ret_eq_pure, pure_bind', iterK]
  rfl

theorem observe_interpWith (t : CTree E C X) :
    (interpWith h dec t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interpWith h dec q))
      | .guard q => .guard (interpWith h dec q)
      | .vis e k => (h e >>= fun x => .guard (interpWith h dec (k (dec e x)))).observe
      | .br c k => .br (Subeffect.map c).1 fun x => .guard (interpWith h dec (k ((Subeffect.map c).2 x))) := by
  rw [← mk_observe t]
  cases t.observe with
  | ret r => rw [show CTree.mk (.ret r) = (pure r : CTree E C X) from ext_observe (by simp), interpWith_ret]; simp
  | stuck => rw [show CTree.mk .stuck = (.stuck : CTree E C X) from ext_observe (by simp), interpWith_stuck]; simp
  | step q => rw [show CTree.mk (.step q) = q.step from ext_observe (by simp), interpWith_step]; simp
  | guard q => rw [show CTree.mk (.guard q) = q.guard from ext_observe (by simp), interpWith_guard]; simp
  | vis e k => rw [show CTree.mk (.vis e k) = .vis e k from ext_observe (by simp), interpWith_vis]; simp
  | br c k =>
    rw [show CTree.mk (.br c k) = .br c k from ext_observe (by simp), interpWith_br']
    simp only [CTree.br', observe_br, observe_mk]

theorem interpWith_equ {t u : CTree E C X} (he : t ≅ u) : interpWith h dec t ≅ interpWith h dec u := by
  let R (a b : CTree F D X) := ∃ t u : CTree E C X,
    t ≅ u ∧ a = interpWith h dec t ∧ b = interpWith h dec u
  have next {t u : CTree E C X} (e : t ≅ u) : R (interpWith h dec t) (interpWith h dec u) :=
    ⟨t, u, e, rfl, rfl⟩
  refine equ_coind_upto_bind R ?_ _ _ (next he)
  rintro _ _ ⟨t, u, he, rfl, rfl⟩
  rw [observe_interpWith, observe_interpWith]
  have he := equ_unfold.1 he
  generalize t.observe = o, u.observe = p at he ⊢
  cases he with
  | ret r => exact .ret r
  | stuck => exact .stuck
  | guard e => exact .guard (.of_rel (next e))
  | step e => exact .step (BindClos.guard (next e))
  | vis e hk => exact EqF.bind_guard (h e) _ _ fun x => next (hk (dec e x))
  | br c hk => exact .br _ fun x => BindClos.guard (next (hk ((Subeffect.map c).2 x)))

theorem interpWith_bind (t : CTree E C X) (k : X → CTree E C Y) :
    interpWith h dec (t >>= k) = interpWith h dec t >>= fun x => interpWith h dec (k x) := by
  apply equ_iff_eq.1
  let R (a b : CTree F D Y) := ∃ t : CTree E C X,
    a = interpWith h dec (t >>= k) ∧ b = interpWith h dec t >>= fun x => interpWith h dec (k x)
  refine equ_coind_upto_bind R ?_ _ _ ⟨t, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [observe_interpWith, observe_bind, observe_bind, observe_interpWith]
  cases t.observe with
  | ret x =>
    simp only [CTreeF.bind]
    rw [observe_interpWith]
    exact EqF.refl (fun a => BindClos.refl a) _
  | stuck => exact .stuck
  | step q =>
    simp only [CTreeF.bind, guard_bind]
    exact .step (BindClos.guard ⟨q, rfl, rfl⟩)
  | guard q =>
    simp only [CTreeF.bind]
    exact .guard (BindClos.of_rel ⟨q, rfl, rfl⟩)
  | vis e g =>
    rw [show CTreeF.bind (CTreeF.vis e g) k = .vis e fun x => g x >>= k from rfl]
    dsimp only
    rw [← observe_bind, bind_assoc]
    simp only [guard_bind]
    exact EqF.bind_guard (h e) _ _ fun a => ⟨g (dec e a), rfl, rfl⟩
  | br c g =>
    simp only [CTreeF.bind, guard_bind]
    exact .br _ fun x => BindClos.guard ⟨_, rfl, rfl⟩

theorem interpWith_map (f : X → Y) (t : CTree E C X) :
    interpWith h dec (f <$> t) = f <$> interpWith h dec t := by
  rw [map_eq_bind_pure, interpWith_bind, map_eq_bind_pure]
  simp only [interpWith_ret]

end interpWith

section interpLaws
universe u
open CTree
open ITree (Effect Subeffect)
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type u}

def interp (h : (e : E.I) → CTree F D (E.O e)) {X : Type u} (t : CTree E C X) : CTree F D X :=
  interpWith h (fun _ => id) t

variable (h : (e : E.I) → CTree F D (E.O e))

@[simp] theorem interp_ret (x : X) : interp h (pure x : CTree E C X) = pure x := interpWith_ret _ _ x
@[simp] theorem interp_stuck : interp h (.stuck : CTree E C X) = .stuck := interpWith_stuck _ _
@[simp] theorem interp_step (t : CTree E C X) :
    interp h t.step = .step (.guard (interp h t)) := interpWith_step _ _ t
@[simp] theorem interp_guard (t : CTree E C X) : interp h t.guard = .guard (interp h t) :=
  interpWith_guard _ _ t
@[simp] theorem interp_vis (e : E.I) (k : E.O e → CTree E C X) :
    interp h (.vis e k) = h e >>= fun x => .guard (interp h (k x)) := interpWith_vis _ _ e k
@[simp] theorem interp_br' (c : C.I) (k : C.O c → CTree E C X) :
    interp h (.br c k) = .br' c fun x => .guard (interp h (k x)) := interpWith_br' _ _ c k

theorem interp_br (c : C.I) (k : C.O c → CTree E C X) :
    interp h (.br c k) = CTree.branch' C c >>= fun x => .guard (interp h (k x)) := by
  rw [interp_br']; simp only [CTree.branch', br'_bind, pure_bind']

@[simp] theorem interp_trigger (e : E.I) : interp h (CTree.trigger (B := C) e) =
    h e >>= fun x => .guard (pure x) := by
  simp only [CTree.trigger, interp_vis, interp_ret]

theorem interp_map (f : X → Y) (t : CTree E C X) :
    interp h (f <$> t) = f <$> interp h t :=
  interpWith_map h (fun _ => id) f t

theorem interp_bind (t : CTree E C X) (k : X → CTree E C Y) :
    interp h (t >>= k) = interp h t >>= fun x => interp h (k x) :=
  interpWith_bind h (fun _ => id) t k

theorem observe_interp (t : CTree E C X) :
    (interp h t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interp h q))
      | .guard q => .guard (interp h q)
      | .vis e k => (h e >>= fun x => .guard (interp h (k x))).observe
      | .br c k => .br (Subeffect.map c).1 fun x => .guard (interp h (k ((Subeffect.map c).2 x))) :=
  observe_interpWith h (fun _ => id) t

theorem interp_equ {t u : CTree E C X} (he : t ≅ u) : interp h t ≅ interp h u :=
  interpWith_equ h (fun _ => id) he

end interpLaws

section interpStateWith
open Coinduction CTree
open ITree (Effect Subeffect)
universe u
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type u}
variable {S : Type u} {A : E.I → Type u}

def interpStateBody (h : (e : E.I) → S → CTree F D (A e)) (dec : ∀ e, A e → E.O e × S)
    (p : CTree E C X × S) : CTree F D ((CTree E C X × S) ⊕ (X × S)) :=
  match p.1.observe with
  | .ret r => .ret (.inr (r, p.2))
  | .stuck => .stuck
  | .step t => .step (.ret (.inl (t, p.2)))
  | .guard t => .ret (.inl (t, p.2))
  | .vis e k => h e p.2 >>= fun a => .ret (.inl (k (dec e a).1, (dec e a).2))
  | .br c k => .br' (B₁ := C) c fun x => .ret (.inl (k x, p.2))

def interpStateWith (h : (e : E.I) → S → CTree F D (A e)) (dec : ∀ e, A e → E.O e × S) {X : Type u}
    (t : CTree E C X) (s : S) : CTree F D (X × S) :=
  CTree.iter (t, s) (interpStateBody h dec)

variable (h : (e : E.I) → S → CTree F D (A e)) (dec : ∀ e, A e → E.O e × S)

theorem interpStateWith_unfold (t : CTree E C X) (s : S) :
    interpStateWith h dec t s = interpStateBody h dec (t, s) >>= iterK (interpStateBody h dec) :=
  iter_eq (t, s) _

@[simp] theorem interpStateWith_ret (r : X) (s : S) :
    interpStateWith h dec (pure r : CTree E C X) s = pure (r, s) := by
  rw [interpStateWith_unfold]; simp only [interpStateBody, observe_pure, ret_eq_pure, pure_bind', iterK]

@[simp] theorem interpStateWith_stuck (s : S) :
    interpStateWith h dec (.stuck : CTree E C X) s = .stuck := by
  rw [interpStateWith_unfold]; simp only [interpStateBody, observe_stuck, stuck_bind]

@[simp] theorem interpStateWith_step (t : CTree E C X) (s : S) :
    interpStateWith h dec (.step t) s = .step (.guard (interpStateWith h dec t s)) := by
  rw [interpStateWith_unfold]
  simp only [interpStateBody, observe_step, step_bind, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interpStateWith_guard (t : CTree E C X) (s : S) :
    interpStateWith h dec (.guard t) s = .guard (interpStateWith h dec t s) := by
  rw [interpStateWith_unfold]
  simp only [interpStateBody, observe_guard, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interpStateWith_vis (e : E.I) (k : E.O e → CTree E C X) (s : S) :
    interpStateWith h dec (.vis e k) s =
      h e s >>= fun a => .guard (interpStateWith h dec (k (dec e a).1) (dec e a).2) := by
  rw [interpStateWith_unfold]
  simp only [interpStateBody, observe_vis, bind_assoc, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interpStateWith_br (c : C.I) (k : C.O c → CTree E C X) (s : S) :
    interpStateWith h dec (.br c k) s =
      .br' (B₁ := C) c fun x => .guard (interpStateWith h dec (k x) s) := by
  rw [interpStateWith_unfold]
  simp only [interpStateBody, observe_br, CTree.br', br_bind, ret_eq_pure, pure_bind', iterK]
  rfl

theorem observe_interpStateWith (t : CTree E C X) (s : S) :
    (interpStateWith h dec t s).observe = match t.observe with
      | .ret r => .ret (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interpStateWith h dec t s))
      | .guard t => .guard (interpStateWith h dec t s)
      | .vis e k => (h e s >>= fun a => .guard (interpStateWith h dec (k (dec e a).1) (dec e a).2)).observe
      | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
          .guard (interpStateWith h dec (k ((Subeffect.map (E₂ := D) c).2 x)) s) := by
  rw [← mk_observe t]
  cases t.observe with
  | ret r => rw [show CTree.mk (.ret r) = (pure r : CTree E C X) from ext_observe (by simp), interpStateWith_ret]; simp
  | stuck => rw [show CTree.mk .stuck = (.stuck : CTree E C X) from ext_observe (by simp), interpStateWith_stuck]; simp
  | step q => rw [show CTree.mk (.step q) = q.step from ext_observe (by simp), interpStateWith_step]; simp
  | guard q => rw [show CTree.mk (.guard q) = q.guard from ext_observe (by simp), interpStateWith_guard]; simp
  | vis e k => rw [show CTree.mk (.vis e k) = .vis e k from ext_observe (by simp), interpStateWith_vis]; simp
  | br c k =>
    rw [show CTree.mk (.br c k) = .br c k from ext_observe (by simp), interpStateWith_br]
    simp only [CTree.br', observe_br, observe_mk]

theorem interpStateWith_bind (t : CTree E C X) (k : X → CTree E C Y) (s : S) :
    interpStateWith h dec (t >>= k) s =
      interpStateWith h dec t s >>= fun xs => interpStateWith h dec (k xs.1) xs.2 := by
  apply equ_iff_eq.1
  let R (a b : CTree F D (Y × S)) := ∃ (t : CTree E C X) (s : S),
    a = interpStateWith h dec (t >>= k) s ∧
      b = interpStateWith h dec t s >>= fun xs => interpStateWith h dec (k xs.1) xs.2
  refine equ_coind_upto_bind R ?_ _ _ ⟨t, s, rfl, rfl⟩
  rintro _ _ ⟨t, s, rfl, rfl⟩
  rw [observe_interpStateWith, observe_bind, observe_bind, observe_interpStateWith]
  cases t.observe with
  | ret x =>
    simp only [CTreeF.bind]
    rw [observe_interpStateWith]
    exact EqF.refl (fun a => BindClos.refl a) _
  | stuck => exact .stuck
  | step q =>
    simp only [CTreeF.bind, guard_bind]
    exact .step (BindClos.guard ⟨q, s, rfl, rfl⟩)
  | guard q =>
    simp only [CTreeF.bind]
    exact .guard (BindClos.of_rel ⟨q, s, rfl, rfl⟩)
  | vis e g =>
    rw [show CTreeF.bind (CTreeF.vis e g) k = .vis e fun x => g x >>= k from rfl]
    dsimp only
    rw [← observe_bind, bind_assoc]
    simp only [guard_bind]
    exact EqF.bind_guard (h e s) _ _ fun a => ⟨g (dec e a).1, (dec e a).2, rfl, rfl⟩
  | br c g =>
    simp only [CTreeF.bind, guard_bind]
    exact .br _ fun x => BindClos.guard ⟨_, s, rfl, rfl⟩

theorem interpStateWith_map (f : X → Y) (t : CTree E C X) (s : S) :
    interpStateWith h dec (f <$> t) s = (fun p => (f p.1, p.2)) <$> interpStateWith h dec t s := by
  rw [map_eq_bind_pure, interpStateWith_bind, map_eq_bind_pure]
  simp only [interpStateWith_ret]

theorem interpStateWith_equ {t t' : CTree E C X} (ht : t ≅ t') (s : S) :
    interpStateWith h dec t s ≅ interpStateWith h dec t' s := by
  let R (a b : CTree F D (X × S)) := ∃ (t t' : CTree E C X) (s : S),
    t ≅ t' ∧ a = interpStateWith h dec t s ∧ b = interpStateWith h dec t' s
  have next {t u : CTree E C X} (ht : t ≅ u) (s : S) :
      R (interpStateWith h dec t s) (interpStateWith h dec u s) := ⟨_, _, s, ht, rfl, rfl⟩
  refine equ_coind_upto_bind R ?_ _ _ (next ht s)
  rintro _ _ ⟨t, u, s, ht, rfl, rfl⟩
  rw [observe_interpStateWith, observe_interpStateWith]
  have ho := equ_unfold.1 ht
  generalize t.observe = o, u.observe = p at ho ⊢
  cases ho with
  | ret r => exact .ret (r, s)
  | stuck => exact .stuck
  | step ht => exact .step (BindClos.guard (next ht s))
  | guard ht => exact .guard (BindClos.of_rel (next ht s))
  | vis e hk => exact EqF.bind_guard (h e s) _ _ fun a => next (hk (dec e a).1) (dec e a).2
  | br c hk => exact .br _ fun x =>
      BindClos.guard (next (hk ((Subeffect.map (E₂ := D) c).2 x)) s)

end interpStateWith

section interp_stateLaws
universe u
open CTree
open ITree (Effect Subeffect)
variable {E F C D : Effect.{u}} [C -< D] {S : Type u} {X Y I : Type u}

def interp_state (h : (e : E.I) → StateT S (CTree F D) (E.O e)) {X : Type u} (t : CTree E C X) :
    StateT S (CTree F D) X :=
  interpStateWith h (fun _ => id) t

variable (h : (e : E.I) → StateT S (CTree F D) (E.O e))

@[simp] theorem interp_state_ret (r : X) (s : S) :
    interp_state h (pure r : CTree E C X) s = pure (r, s) := interpStateWith_ret _ _ r s

@[simp] theorem interp_state_stuck (s : S) :
    interp_state h (.stuck : CTree E C X) s = .stuck := interpStateWith_stuck _ _ s

@[simp] theorem interp_state_step (t : CTree E C X) (s : S) :
    interp_state h (.step t) s = .step (.guard (interp_state h t s)) := interpStateWith_step _ _ t s

@[simp] theorem interp_state_guard (t : CTree E C X) (s : S) :
    interp_state h (.guard t) s = .guard (interp_state h t s) := interpStateWith_guard _ _ t s

@[simp] theorem interp_state_vis (e : E.I) (k : E.O e → CTree E C X) (s : S) :
    interp_state h (.vis e k) s = h e s >>= fun xs => .guard (interp_state h (k xs.1) xs.2) :=
  interpStateWith_vis _ _ e k s

@[simp] theorem interp_state_br (c : C.I) (k : C.O c → CTree E C X) (s : S) :
    interp_state h (.br c k) s =
      CTree.branch' C c >>= fun x => .guard (interp_state h (k x) s) := by
  unfold interp_state
  rw [interpStateWith_br]; simp only [CTree.branch', br'_bind, pure_bind']

@[simp] theorem interp_state_trigger (e : E.I) (s : S) :
    interp_state h (CTree.trigger e : CTree E C (E.O e)) s =
      h e s >>= fun xs => .guard (pure xs) := by
  simp only [CTree.trigger, interp_state_vis, interp_state_ret]

theorem interp_state_map (f : X → Y) (t : CTree E C X) (s : S) :
    interp_state h (f <$> t) s = (fun p => (f p.1, p.2)) <$> interp_state h t s :=
  interpStateWith_map h (fun _ => id) f t s

theorem interp_state_bind (t : CTree E C X) (k : X → CTree E C Y) (s : S) :
    interp_state h (t >>= k) s = interp_state h t s >>= fun xs => interp_state h (k xs.1) xs.2 :=
  interpStateWith_bind h (fun _ => id) t k s

theorem observe_interp_state (t : CTree E C X) (s : S) :
    (interp_state h t s).observe = match t.observe with
      | .ret r => .ret (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interp_state h t s))
      | .guard t => .guard (interp_state h t s)
      | .vis e k => (h e s >>= fun xs => .guard (interp_state h (k xs.1) xs.2)).observe
      | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
          .guard (interp_state h (k ((Subeffect.map (E₂ := D) c).2 x)) s) :=
  observe_interpStateWith h (fun _ => id) t s

theorem interp_state_equ {t t' : CTree E C X} (ht : t ≅ t') (s : S) :
    interp_state h t s ≅ interp_state h t' s :=
  interpStateWith_equ h (fun _ => id) ht s

end interp_stateLaws
end CTree
