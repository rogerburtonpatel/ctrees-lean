/- SPDX-License-Identifier: MIT -/
import ITree.Effect
import ITree.InterpM
import CTree.Core.Utils
import CTree.Core.Index
import CTree.Core.Base

section
universe u
namespace CTree
open ITree (Effect Subeffect)

variable {E B : Effect.{u}} {R S T I : Type u}
open CTree

def CTree.vis (e : E.I) (k : E.O e → CTree E B R) : CTree E B R := .visP ⟨e, k⟩

def CTree.br (c : B.I) (k : B.O c → CTree E B R) : CTree E B R := .brP ⟨c, k⟩

def CTree.brS (c : B.I) (k : B.O c → CTree E B R) : CTree E B R := .br c fun x => .step (k x)

theorem brS_eq (c : B.I) (k : B.O c → CTree E B R) :
    CTree.brS c k = .br c fun x => .step (k x) := rfl

def CTreeF.toTree : CTreeF E B R (CTree E B R) → CTree E B R := CTree.mk

@[simp] theorem observe_toTree (o : CTreeF E B R (CTree E B R)) : o.toTree.observe = o :=
  observe_mk o

@[simp] theorem observe_ret (r : R) : (CTree.ret r : CTree E B R).observe = .ret r :=
  observe_mk (.ret r)
@[simp] theorem observe_stuck : (CTree.stuck : CTree E B R).observe = .stuck := observe_mk .stuck
@[simp] theorem observe_step (t : CTree E B R) : t.step.observe = .step t := observe_mk (.step t)
@[simp] theorem observe_guard (t : CTree E B R) : t.guard.observe = .guard t := observe_mk (.guard t)
@[simp] theorem observe_vis (e : E.I) (k : E.O e → CTree E B R) :
    (CTree.vis e k).observe = .vis e k := observe_mk (.vis e k)
@[simp] theorem observe_br (c : B.I) (k : B.O c → CTree E B R) :
    (CTree.br c k).observe = .br c k := observe_mk (.br c k)
@[simp] theorem observe_brS (c : B.I) (k : B.O c → CTree E B R) :
    (CTree.brS c k).observe = .br c fun x => .step (k x) := observe_br c _

theorem ext_observe {t u : CTree E B R} (h : t.observe = u.observe) : t = u := observe_injective h

def CTree.map (f : R → S) : CTree E B R → CTree E B S :=
  corec fun t => CTreeF.map f id t.observe

def bindStep (k : R → CTree E B S) :
    CTree E B R ⊕ CTree E B S → CTreeF E B S (CTree E B R ⊕ CTree E B S)
  | .inl t => match t.observe with
    | .ret r => CTreeF.map id .inr (k r).observe
    | .stuck => .stuck
    | .step t => .step (.inl t)
    | .guard t => .guard (.inl t)
    | .vis e h => .vis e fun x => .inl (h x)
    | .br c h => .br c fun x => .inl (h x)
  | .inr u => CTreeF.map id .inr u.observe

def CTree.bind (t : CTree E B R) (k : R → CTree E B S) : CTree E B S :=
  corec (bindStep k) (.inl t)

theorem corec_bindStep_inr (k : R → CTree E B S) (u : CTree E B S) :
    corec (bindStep k) (.inr u) = u :=
  bisim (fun a b => a = corec (bindStep k) (.inr b))
    (by
      rintro _ u rfl
      rw [observe_corec]
      simp only [bindStep]
      cases u.observe with
      | ret => exact .ret rfl
      | stuck => exact .stuck
      | step => exact .step rfl
      | guard => exact .guard rfl
      | vis e g => exact .vis e fun _ => rfl
      | br c g => exact .br c fun _ => rfl)
    rfl

instance : Monad (CTree E B) where
  pure := CTree.ret
  bind := CTree.bind
  map := CTree.map

@[simp] theorem ret_eq_pure (r : R) : (CTree.ret r : CTree E B R) = pure r := rfl
@[simp] theorem bind_eq (t : CTree E B R) (k : R → CTree E B S) : CTree.bind t k = t >>= k := rfl
@[simp] theorem map_eq (f : R → S) (t : CTree E B R) : CTree.map f t = f <$> t := rfl

@[simp] theorem observe_pure (r : R) : (pure r : CTree E B R).observe = .ret r := observe_ret r

def CTreeF.bind (o : CTreeF E B R (CTree E B R)) (k : R → CTree E B S) :
    CTreeF E B S (CTree E B S) :=
  match o with
  | .ret r => (k r).observe
  | .stuck => .stuck
  | .step t => .step (t >>= k)
  | .guard t => .guard (t >>= k)
  | .vis e h => .vis e fun x => h x >>= k
  | .br c h => .br c fun x => h x >>= k

theorem observe_bind (t : CTree E B R) (k : R → CTree E B S) :
    (t >>= k).observe = CTreeF.bind t.observe k := by
  change (corec (bindStep k) (.inl t)).observe = _
  rw [observe_corec]
  simp only [bindStep]
  cases t.observe with
  | ret r =>
    simp only [CTreeF.bind]
    cases (k r).observe <;> simp only [CTreeF.map, Function.comp_def, corec_bindStep_inr, id] <;> rfl
  | _ => rfl

theorem observe_map (f : R → S) (t : CTree E B R) :
    (f <$> t).observe = CTreeF.map f (f <$> ·) t.observe := by
  change (corec (fun t => CTreeF.map f id t.observe) t).observe = _
  rw [observe_corec]
  cases t.observe <;> rfl

@[simp] theorem pure_bind' (r : R) (k : R → CTree E B S) : pure r >>= k = k r :=
  ext_observe (by rw [observe_bind, observe_pure]; rfl)
@[simp] theorem stuck_bind (k : R → CTree E B S) : CTree.stuck >>= k = .stuck :=
  ext_observe (by rw [observe_bind, observe_stuck, observe_stuck]; rfl)
@[simp] theorem step_bind (t : CTree E B R) (k : R → CTree E B S) :
    t.step >>= k = .step (t >>= k) :=
  ext_observe (by rw [observe_bind, observe_step, observe_step]; rfl)
@[simp] theorem guard_bind (t : CTree E B R) (k : R → CTree E B S) :
    t.guard >>= k = .guard (t >>= k) :=
  ext_observe (by rw [observe_bind, observe_guard, observe_guard]; rfl)
@[simp] theorem vis_bind (e : E.I) (h : E.O e → CTree E B R) (k : R → CTree E B S) :
    CTree.vis e h >>= k = .vis e fun x => h x >>= k :=
  ext_observe (by rw [observe_bind, observe_vis, observe_vis]; rfl)
@[simp] theorem br_bind (c : B.I) (h : B.O c → CTree E B R) (k : R → CTree E B S) :
    CTree.br c h >>= k = .br c fun x => h x >>= k :=
  ext_observe (by rw [observe_bind, observe_br, observe_br]; rfl)
@[simp] theorem brS_bind (c : B.I) (h : B.O c → CTree E B R) (k : R → CTree E B S) :
    CTree.brS c h >>= k = .brS c fun x => h x >>= k := by
  simp only [CTree.brS, br_bind, step_bind]

@[simp] theorem map_ret (f : R → S) (r : R) : f <$> (pure r : CTree E B R) = pure (f r) :=
  ext_observe (by rw [observe_map, observe_pure, observe_pure]; rfl)
@[simp] theorem map_stuck (f : R → S) : f <$> (CTree.stuck : CTree E B R) = .stuck :=
  ext_observe (by rw [observe_map, observe_stuck, observe_stuck]; rfl)
@[simp] theorem map_step (f : R → S) (t : CTree E B R) : f <$> t.step = (f <$> t).step :=
  ext_observe (by rw [observe_map, observe_step, observe_step]; rfl)
@[simp] theorem map_guard (f : R → S) (t : CTree E B R) : f <$> t.guard = (f <$> t).guard :=
  ext_observe (by rw [observe_map, observe_guard, observe_guard]; rfl)
@[simp] theorem map_vis (f : R → S) (e : E.I) (h : E.O e → CTree E B R) :
    f <$> CTree.vis e h = .vis e fun x => f <$> h x :=
  ext_observe (by rw [observe_map, observe_vis, observe_vis]; rfl)
@[simp] theorem map_br (f : R → S) (c : B.I) (h : B.O c → CTree E B R) :
    f <$> CTree.br c h = .br c fun x => f <$> h x :=
  ext_observe (by rw [observe_map, observe_br, observe_br]; rfl)
@[simp] theorem map_brS (f : R → S) (c : B.I) (h : B.O c → CTree E B R) :
    f <$> CTree.brS c h = .brS c fun x => f <$> h x := by
  simp only [CTree.brS, map_br, map_step]

theorem bind_pure (t : CTree E B R) : t >>= pure = t :=
  bisim_upto_eq (fun a b => a = b >>= pure)
    (by
      rintro _ t rfl
      rw [observe_bind]
      cases t.observe with
      | ret r => exact .ret rfl
      | stuck => exact .stuck
      | step t => exact .step (.inr rfl)
      | guard t => exact .guard (.inr rfl)
      | vis e h => exact .vis e fun x => .inr rfl
      | br c h => exact .br c fun x => .inr rfl)
    rfl

theorem bind_assoc (t : CTree E B R) (k : R → CTree E B S) (h : S → CTree E B T) :
    (t >>= k) >>= h = t >>= fun x => k x >>= h :=
  bisim_upto_eq (fun a b => ∃ t, a = (t >>= k) >>= h ∧ b = t >>= fun x => k x >>= h)
    (by
      rintro _ _ ⟨t, rfl, rfl⟩
      rw [observe_bind, observe_bind, observe_bind]
      cases t.observe with
      | ret r =>
        simp only [CTreeF.bind]
        rw [observe_bind]
        exact CTreeF.rel_refl (fun _ => .inl rfl) _
      | stuck => exact .stuck
      | step t => exact .step (.inr ⟨t, rfl, rfl⟩)
      | guard t => exact .guard (.inr ⟨t, rfl, rfl⟩)
      | vis e g => exact .vis e fun x => .inr ⟨g x, rfl, rfl⟩
      | br c g => exact .br c fun x => .inr ⟨g x, rfl, rfl⟩)
    ⟨t, rfl, rfl⟩

theorem map_eq_bind_pure (f : R → S) (t : CTree E B R) :
    f <$> t = t >>= fun x => pure (f x) :=
  bisim_upto_eq (fun a b => ∃ t, a = f <$> t ∧ b = t >>= fun x => pure (f x))
    (by
      rintro _ _ ⟨t, rfl, rfl⟩
      rw [observe_map, observe_bind]
      cases t.observe with
      | ret r => exact .ret rfl
      | stuck => exact .stuck
      | step t => exact .step (.inr ⟨t, rfl, rfl⟩)
      | guard t => exact .guard (.inr ⟨t, rfl, rfl⟩)
      | vis e g => exact .vis e fun x => .inr ⟨g x, rfl, rfl⟩
      | br c g => exact .br c fun x => .inr ⟨g x, rfl, rfl⟩)
    ⟨t, rfl, rfl⟩

theorem map_id (t : CTree E B R) : id <$> t = t := by
  rw [map_eq_bind_pure]; exact bind_pure t

theorem bind_map (f : R → S) (t : CTree E B R) (k : S → CTree E B T) :
    (f <$> t) >>= k = t >>= (k ∘ f) := by
  rw [map_eq_bind_pure, bind_assoc]; simp only [pure_bind']; rfl

theorem map_bind (f : S → T) (t : CTree E B R) (k : R → CTree E B S) :
    f <$> (t >>= k) = t >>= fun x => f <$> k x := by
  rw [map_eq_bind_pure, bind_assoc]; simp only [map_eq_bind_pure]

theorem map_map (f : R → S) (g : S → T) (t : CTree E B R) :
    g <$> (f <$> t) = (g ∘ f) <$> t := by
  rw [map_eq_bind_pure g, bind_map, map_eq_bind_pure]; rfl

instance : LawfulMonad (CTree E B) :=
  LawfulMonad.mk' _ map_id (fun _ _ => pure_bind' _ _) bind_assoc
    (bind_pure_comp := fun f t => (map_eq_bind_pure f t).symm)

@[simp] theorem ret_eq_ret_iff {r s : R} : (CTree.ret r : CTree E B R) = .ret s ↔ r = s := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg CTree.observe h
  simp only [observe_ret] at this
  cases this; rfl
@[simp] theorem step_eq_step_iff {t u : CTree E B R} : t.step = u.step ↔ t = u := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg CTree.observe h
  simp only [observe_step] at this
  cases this; rfl
@[simp] theorem guard_eq_guard_iff {t u : CTree E B R} : t.guard = u.guard ↔ t = u := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg CTree.observe h
  simp only [observe_guard] at this
  cases this; rfl
@[simp] theorem vis_eq_vis_iff {e : E.I} {k h : E.O e → CTree E B R} :
    CTree.vis e k = .vis e h ↔ k = h := by
  refine ⟨fun hh => ?_, fun hh => hh ▸ rfl⟩
  have := congrArg CTree.observe hh
  simp only [observe_vis] at this
  cases this; rfl
@[simp] theorem br_eq_br_iff {c : B.I} {k h : B.O c → CTree E B R} :
    CTree.br c k = .br c h ↔ k = h := by
  refine ⟨fun hh => ?_, fun hh => hh ▸ rfl⟩
  have := congrArg CTree.observe hh
  simp only [observe_br] at this
  cases this; rfl

def CTree.vis' {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (k : E₁.O e → CTree E B R) :
    CTree E B R :=
  .vis (Subeffect.map e).1 fun x => k ((Subeffect.map e).2 x)

def CTree.br' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B R) :
    CTree E B R :=
  .br (Subeffect.map c).1 fun x => k ((Subeffect.map c).2 x)

def CTree.brS' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B R) :
    CTree E B R :=
  .br' c fun x => .step (k x)

class LawfulSubeffect (E₁ E₂ : Effect.{u}) [E₁ -< E₂] : Prop where
  map_surj : ∀ (i : E₁.I) (x : E₁.O i), ∃ y, (Subeffect.map (E₂ := E₂) i).2 y = x

instance {E₁ : Effect.{u}} : LawfulSubeffect E₁ E₁ := ⟨fun _ x => ⟨x, rfl⟩⟩

instance {E₁ E₂ E' : Effect.{u}} [E₁ -< E'] [E₂ -< E'] [h₁ : LawfulSubeffect E₁ E']
    [h₂ : LawfulSubeffect E₂ E'] : LawfulSubeffect (E₁ ⊕ₑ E₂) E' where
  map_surj
    | .inl i, x => h₁.map_surj i x
    | .inr i, x => h₂.map_surj i x

instance (priority := mid) {E₁ E₂ E' : Effect.{u}} [E₁ -< E₂] [h : LawfulSubeffect E₁ E₂] :
    LawfulSubeffect E₁ (E₂ ⊕ₑ E') where
  map_surj i x := h.map_surj i x

instance (priority := low) {E₁ E₂ E' : Effect.{u}} [E₁ -< E₂] [h : LawfulSubeffect E₁ E₂] :
    LawfulSubeffect E₁ (E' ⊕ₑ E₂) where
  map_surj i x := h.map_surj i x

def CTree.trigger (e : E.I) : CTree E B (E.O e) := .vis e pure
def CTree.trigger' (E₁ : Effect.{u}) [E₁ -< E] (e : E₁.I) : CTree E B (E₁.O e) := .vis' e pure
def CTree.branch (c : B.I) : CTree E B (B.O c) := .br c pure
def CTree.branch' (B₁ : Effect.{u}) [B₁ -< B] (c : B₁.I) : CTree E B (B₁.O c) := .br' c pure

@[simp] theorem vis'_bind {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (h : E₁.O e → CTree E B R)
    (k : R → CTree E B S) : CTree.vis' e h >>= k = .vis' e fun x => h x >>= k := vis_bind _ _ _
@[simp] theorem br'_bind {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (h : B₁.O c → CTree E B R)
    (k : R → CTree E B S) : CTree.br' c h >>= k = .br' c fun x => h x >>= k := br_bind _ _ _
@[simp] theorem brS'_bind {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (h : B₁.O c → CTree E B R)
    (k : R → CTree E B S) : CTree.brS' c h >>= k = .brS' c fun x => h x >>= k := by
  simp only [CTree.brS', br'_bind, step_bind]

section Branching
variable (t u : CTree E B R)

def CTree.br2 [B2 -< B] : CTree E B R :=
  .br' (B₁ := B2) ⟨⟩ fun b : ULift Bool => if b.down then t else u
def CTree.brS2 [B2 -< B] : CTree E B R :=
  .brS' (B₁ := B2) ⟨⟩ fun b : ULift Bool => if b.down then t else u
def CTree.brn [Bn -< B] (n : Nat) (k : Fin n → CTree E B R) : CTree E B R :=
  .br' (B₁ := Bn) ⟨n⟩ fun x : ULift (Fin n) => k x.down
def CTree.brSn [Bn -< B] (n : Nat) (k : Fin n → CTree E B R) : CTree E B R :=
  .brS' (B₁ := Bn) ⟨n⟩ fun x : ULift (Fin n) => k x.down

end Branching

def iterK (s : I → CTree E B (I ⊕ R)) (iter : I → CTree E B R) : I ⊕ R → CTree E B R
  | .inl j => .guard (iter j)
  | .inr r => .ret r

def iterStep (s : I → CTree E B (I ⊕ R)) (t : CTree E B (I ⊕ R)) :
    CTreeF E B R (CTree E B (I ⊕ R)) :=
  match t.observe with
  | .ret (.inl j) => .guard (s j)
  | .ret (.inr r) => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis e h => .vis e h
  | .br c h => .br c h

def CTree.iter (i : I) (s : I → CTree E B (I ⊕ R)) : CTree E B R := corec (iterStep s) (s i)

theorem iter_def (i : I) (s : I → CTree E B (I ⊕ R)) : CTree.iter i s = corec (iterStep s) (s i) := rfl

theorem corec_iterStep (s : I → CTree E B (I ⊕ R)) (t : CTree E B (I ⊕ R)) :
    corec (iterStep s) t = t >>= iterK s (fun j => CTree.iter j s) :=
  bisim_upto_eq (fun a b => ∃ t, a = corec (iterStep s) t ∧ b = t >>= iterK s (fun j => CTree.iter j s))
    (by
      rintro _ _ ⟨t, rfl, rfl⟩
      rw [observe_corec, observe_bind]
      simp only [iterStep]
      cases t.observe with
      | ret x =>
        cases x with
        | inl j =>
          simp only [CTreeF.map, CTreeF.bind, iterK, observe_guard]
          exact .guard (.inl (iter_def j s).symm)
        | inr r => exact .ret rfl
      | stuck => exact .stuck
      | step t => exact .step (.inr ⟨t, rfl, rfl⟩)
      | guard t => exact .guard (.inr ⟨t, rfl, rfl⟩)
      | vis e g => exact .vis e fun x => .inr ⟨g x, rfl, rfl⟩
      | br c g => exact .br c fun x => .inr ⟨g x, rfl, rfl⟩)
    ⟨t, rfl, rfl⟩

theorem iter_eq (i : I) (s : I → CTree E B (I ⊕ R)) :
    CTree.iter i s = s i >>= iterK s (fun j => CTree.iter j s) :=
  corec_iterStep s (s i)

theorem observe_iter (i : I) (s : I → CTree E B (I ⊕ R)) :
    (CTree.iter i s).observe = (s i >>= iterK s (fun j => CTree.iter j s)).observe := by
  rw [iter_eq]

def bindK (k : R → CTree E B S) : I ⊕ R → CTree E B (I ⊕ S)
  | .inl j => .ret (.inl j)
  | .inr r => Sum.inr <$> k r

theorem iterK_inr (s : I → CTree E B (I ⊕ R)) (it : I → CTree E B R) (r : R) :
    iterK s it (.inr r) = pure r := rfl

theorem iter_bind (i : I) (s : I → CTree E B (I ⊕ R)) (k : R → CTree E B S) :
    CTree.iter i s >>= k = .iter i fun j => s j >>= bindK k := by
  let s' : I → CTree E B (I ⊕ S) := fun j => s j >>= bindK k
  let F : I ⊕ R → CTree E B S := fun x => iterK s (fun j => CTree.iter j s) x >>= k
  let G : I ⊕ R → CTree E B S := fun x => bindK k x >>= iterK s' (fun j => CTree.iter j s')
  have hF : ∀ j, CTree.iter j s >>= k = s j >>= F := fun j => by
    rw [iter_eq, bind_assoc]
  have hG : ∀ j, CTree.iter j s' = s j >>= G := fun j => by
    rw [iter_eq]; exact bind_assoc _ _ _
  suffices h : ∀ t : CTree E B (I ⊕ R), t >>= F = t >>= G by
    rw [hF, hG]; exact h (s i)
  intro t
  refine bisim_upto_eq (fun a b => ∃ t, a = t >>= F ∧ b = t >>= G) ?_ ⟨t, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [observe_bind, observe_bind]
  cases t.observe with
  | ret x =>
    cases x with
    | inl j =>
      have hl : F (.inl j) = .guard (CTree.iter j s >>= k) := by
        simp only [F, iterK, guard_bind]
      have hr : G (.inl j) = .guard (CTree.iter j s') := by
        simp only [G, bindK, ret_eq_pure, pure_bind', iterK]
      simp only [CTreeF.bind]
      rw [hl, hr, observe_guard, observe_guard]
      exact .guard (.inr ⟨s j, hF j, hG j⟩)
    | inr r =>
      have : G (.inr r) = k r := by
        simp only [G, bindK, bind_map]
        exact bind_pure (k r)
      have hf : F (.inr r) = k r := by
        simp only [F, iterK, ret_eq_pure, pure_bind']
      simp only [CTreeF.bind]
      rw [this, hf]
      exact CTreeF.rel_refl (r := fun a b => a = b ∨ ∃ t, a = t >>= F ∧ b = t >>= G) (fun _ => .inl rfl) _
  | stuck => exact .stuck
  | step t => exact .step (.inr ⟨t, rfl, rfl⟩)
  | guard t => exact .guard (.inr ⟨t, rfl, rfl⟩)
  | vis e g => exact .vis e fun x => .inr ⟨g x, rfl, rfl⟩
  | br c g => exact .br c fun x => .inr ⟨g x, rfl, rfl⟩

def CTree.spin : CTree E B R := corec (fun _ : PUnit.{u+1} => .guard ⟨⟩) ⟨⟩
def CTree.spinS : CTree E B R :=
  corec (fun b : ULift.{u} Bool => if b.down then .step ⟨false⟩ else .guard ⟨true⟩) ⟨true⟩
def CTree.spin_gen (c : B.I) : CTree E B R :=
  corec (fun b : ULift.{u} Bool => if b.down then .br c fun _ => ⟨false⟩ else .guard ⟨true⟩) ⟨true⟩
def CTree.spinS_gen (c : B.I) : CTree E B R :=
  corec (fun n : ULift.{u} (Fin 3) => match n.down with
    | 0 => .br c fun _ => ⟨1⟩
    | 1 => .step ⟨2⟩
    | 2 => .guard ⟨0⟩) ⟨0⟩

def CTree.forever (k : R → CTree E B R) (i : R) : CTree E B R :=
  .iter i fun j => Sum.inl <$> k j

def CTree.iterS (s : I → CTree E B (I ⊕ R)) (i : I) : CTree E B R :=
  .iter i fun j => s j >>= fun
    | .inl j' => .step (.ret (.inl j'))
    | .inr r => .ret (.inr r)

@[simp] theorem observe_spin : (CTree.spin : CTree E B R).observe = .guard .spin := by
  unfold CTree.spin; rw [observe_corec]; rfl

theorem spinS_guard : (corec (fun b : ULift.{u} Bool => if b.down then (.step ⟨false⟩ : CTreeF E B R _)
    else .guard ⟨true⟩) ⟨false⟩) = (CTree.spinS : CTree E B R).guard :=
  ext_observe (by rw [observe_corec, observe_guard]; rfl)

@[simp] theorem observe_spinS : (CTree.spinS : CTree E B R).observe = .step (.guard .spinS) := by
  conv => lhs; unfold CTree.spinS
  rw [observe_corec]
  exact congrArg CTreeF.step spinS_guard

theorem spin_gen_guard (c : B.I) :
    (corec (fun b : ULift.{u} Bool => if b.down then (.br c fun _ => ⟨false⟩ : CTreeF E B R _)
      else .guard ⟨true⟩) ⟨false⟩) = (CTree.spin_gen c : CTree E B R).guard :=
  ext_observe (by rw [observe_corec, observe_guard]; rfl)

@[simp] theorem observe_spin_gen (c : B.I) :
    (CTree.spin_gen c : CTree E B R).observe = .br c fun _ => .guard (.spin_gen c) := by
  conv => lhs; unfold CTree.spin_gen
  rw [observe_corec]
  simp only [↓reduceIte, CTreeF.map, id, spin_gen_guard]

theorem spinS_gen_step (c : B.I) :
    (corec (fun n : ULift.{u} (Fin 3) => match n.down with
      | 0 => (.br c fun _ => ⟨1⟩ : CTreeF E B R _)
      | 1 => .step ⟨2⟩
      | 2 => .guard ⟨0⟩) ⟨1⟩) = (CTree.spinS_gen c : CTree E B R).guard.step := by
  refine ext_observe ?_
  rw [observe_corec, observe_step]
  refine congrArg CTreeF.step (ext_observe ?_)
  rw [observe_corec, observe_guard]
  rfl

@[simp] theorem observe_spinS_gen (c : B.I) :
    (CTree.spinS_gen c : CTree E B R).observe = .br c fun _ => .step (.guard (.spinS_gen c)) := by
  conv => lhs; unfold CTree.spinS_gen
  rw [observe_corec]
  simp only [CTreeF.map, spinS_gen_step]

theorem bind_of_observe_guard_self {t : CTree E B R} (ht : t.observe = .guard t) (k : R → CTree E B S)
    {u : CTree E B S} (hu : u.observe = .guard u) : t >>= k = u :=
  bisim (fun a b => a = t >>= k ∧ b = u)
    (by rintro _ _ ⟨rfl, rfl⟩; rw [observe_bind, ht, hu]; exact .guard ⟨rfl, rfl⟩) ⟨rfl, rfl⟩

@[simp] theorem spin_bind (k : R → CTree E B S) : CTree.spin >>= k = .spin :=
  bind_of_observe_guard_self observe_spin k observe_spin

@[simp] theorem spinS_bind (k : R → CTree E B S) : CTree.spinS >>= k = .spinS :=
  bisim (fun a b => (a = CTree.spinS >>= k ∧ b = CTree.spinS) ∨
      (a = (CTree.spinS >>= k).guard ∧ b = CTree.spinS.guard))
    (by
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [observe_bind, observe_spinS, observe_spinS]
        exact .step (.inr ⟨by simp only [CTreeF.bind, guard_bind], rfl⟩)
      · rw [observe_guard, observe_guard]; exact .guard (.inl ⟨rfl, rfl⟩))
    (.inl ⟨rfl, rfl⟩)

@[simp] theorem spin_gen_bind (c : B.I) (k : R → CTree E B S) :
    CTree.spin_gen c >>= k = .spin_gen c :=
  bisim (fun a b => (a = CTree.spin_gen c >>= k ∧ b = CTree.spin_gen c) ∨
      (a = (CTree.spin_gen c >>= k).guard ∧ b = (CTree.spin_gen c).guard))
    (by
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [observe_bind, observe_spin_gen, observe_spin_gen]
        exact .br c fun _ => .inr ⟨by simp only [guard_bind], rfl⟩
      · rw [observe_guard, observe_guard]; exact .guard (.inl ⟨rfl, rfl⟩))
    (.inl ⟨rfl, rfl⟩)

@[simp] theorem spinS_gen_bind (c : B.I) (k : R → CTree E B S) :
    CTree.spinS_gen c >>= k = .spinS_gen c :=
  bisim (fun a b => (a = CTree.spinS_gen c >>= k ∧ b = CTree.spinS_gen c) ∨
      (a = (CTree.spinS_gen c >>= k).guard.step ∧ b = (CTree.spinS_gen c).guard.step) ∨
      (a = (CTree.spinS_gen c >>= k).guard ∧ b = (CTree.spinS_gen c).guard))
    (by
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [observe_bind, observe_spinS_gen, observe_spinS_gen]
        exact .br c fun _ => .inr (.inl ⟨by simp only [step_bind, guard_bind], rfl⟩)
      · rw [observe_step, observe_step]; exact .step (.inr (.inr ⟨rfl, rfl⟩))
      · rw [observe_guard, observe_guard]; exact .guard (.inl ⟨rfl, rfl⟩))
    (.inl ⟨rfl, rfl⟩)

@[simp] theorem map_spin (f : R → S) : f <$> (CTree.spin : CTree E B R) = .spin := by
  rw [map_eq_bind_pure, spin_bind]
@[simp] theorem map_spinS (f : R → S) : f <$> (CTree.spinS : CTree E B R) = .spinS := by
  rw [map_eq_bind_pure, spinS_bind]

theorem observe_forever (k : R → CTree E B R) (i : R) :
    (CTree.forever k i).observe = (k i >>= fun j => .guard (CTree.forever k j)).observe := by
  unfold CTree.forever
  rw [observe_iter, bind_map]
  rfl

theorem observe_iterS (s : I → CTree E B (I ⊕ R)) (i : I) :
    (CTree.iterS s i).observe = (s i >>= fun
      | .inl j => .step (.guard (CTree.iterS s j))
      | .inr r => .ret r).observe := by
  unfold CTree.iterS
  rw [observe_iter, bind_assoc]
  congr 2
  funext a
  cases a <;> simp only [step_bind, ret_eq_pure, pure_bind', iterK]

instance : ITree.MonadIter (CTree E B) := ⟨fun f i => .iter i f⟩

@[simp] theorem iter_eq_monadIter (f : I → CTree E B (I ⊕ R)) (i : I) :
    ITree.MonadIter.iter f i = .iter i f := rfl

instance {E₁ : Effect.{u}} [E₁ -< E] : MonadTrigger E₁ (CTree E B) := ⟨CTree.trigger' E₁⟩
instance {B₁ : Effect.{u}} [B₁ -< B] : MonadBr B₁ (CTree E B) := ⟨CTree.branch' B₁⟩
instance : MonadStuck (CTree E B) := ⟨.stuck⟩
instance : MonadStep (CTree E B) := ⟨.step (pure ⟨⟩)⟩

end CTree
