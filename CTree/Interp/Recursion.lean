/- SPDX-License-Identifier: MIT -/
import CTree.Interp.Fold

section
namespace CTree
open Coinduction CTree
open ITree (Effect Subeffect)

universe u
variable {D E B : Effect.{u}} {R S : Type u}

section Mrec
variable (ctx : (d : D.I) → CTree (D ⊕ₑ E) B (D.O d))

def mrecBody (t : CTree (D ⊕ₑ E) B R) : CTree E B (CTree (D ⊕ₑ E) B R ⊕ R) :=
  match t.observe with
  | .ret r => .ret (.inr r)
  | .stuck => .stuck
  | .step t => .step (.ret (.inl t))
  | .guard t => .ret (.inl t)
  | .vis (.inl d) k => .ret (.inl (ctx d >>= k))
  | .vis (.inr e) k => .vis e fun x => .ret (.inl (k x))
  | .br c k => .br c fun x => .ret (.inl (k x))

def interp_mrec (t : CTree (D ⊕ₑ E) B R) : CTree E B R := CTree.iter t (mrecBody ctx)

def mrec (d : D.I) : CTree E B (D.O d) := interp_mrec ctx (ctx d)

def trigger_inl1 (d : D.I) : CTree (D ⊕ₑ E) B (D.O d) := CTree.trigger (E := D ⊕ₑ E) (Sum.inl d)

theorem interp_mrec_unfold (t : CTree (D ⊕ₑ E) B R) :
    interp_mrec ctx t = mrecBody ctx t >>= iterK (mrecBody ctx) :=
  iter_eq t _

@[simp] theorem interp_mrec_ret (r : R) : interp_mrec ctx (pure r : CTree (D ⊕ₑ E) B R) = pure r := by
  rw [interp_mrec_unfold]; simp only [mrecBody, observe_pure, ret_eq_pure, pure_bind', iterK]

@[simp] theorem interp_mrec_stuck : interp_mrec ctx (.stuck : CTree (D ⊕ₑ E) B R) = .stuck := by
  rw [interp_mrec_unfold]; simp only [mrecBody, observe_stuck, stuck_bind]

@[simp] theorem interp_mrec_step (t : CTree (D ⊕ₑ E) B R) :
    interp_mrec ctx t.step = .step (.guard (interp_mrec ctx t)) := by
  rw [interp_mrec_unfold]
  simp only [mrecBody, observe_step, step_bind, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interp_mrec_guard (t : CTree (D ⊕ₑ E) B R) :
    interp_mrec ctx t.guard = .guard (interp_mrec ctx t) := by
  rw [interp_mrec_unfold]
  simp only [mrecBody, observe_guard, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interp_mrec_vis_inl (d : D.I) (k : D.O d → CTree (D ⊕ₑ E) B R) :
    interp_mrec ctx (.vis (E := D ⊕ₑ E) (.inl d) k) = .guard (interp_mrec ctx (ctx d >>= k)) := by
  rw [interp_mrec_unfold]
  simp only [mrecBody, observe_vis, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interp_mrec_vis_inr (e : E.I) (k : E.O e → CTree (D ⊕ₑ E) B R) :
    interp_mrec ctx (.vis (E := D ⊕ₑ E) (.inr e) k) = .vis e fun x => .guard (interp_mrec ctx (k x)) := by
  rw [interp_mrec_unfold]
  simp only [mrecBody, observe_vis, vis_bind, ret_eq_pure, pure_bind', iterK]
  rfl

@[simp] theorem interp_mrec_br (c : B.I) (k : B.O c → CTree (D ⊕ₑ E) B R) :
    interp_mrec ctx (.br c k) = .br c fun x => .guard (interp_mrec ctx (k x)) := by
  rw [interp_mrec_unfold]
  simp only [mrecBody, observe_br, br_bind, ret_eq_pure, pure_bind', iterK]
  rfl

theorem observe_interp_mrec (t : CTree (D ⊕ₑ E) B R) :
    (interp_mrec ctx t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step t => .step (.guard (interp_mrec ctx t))
      | .guard t => .guard (interp_mrec ctx t)
      | .vis (.inl d) k => .guard (interp_mrec ctx (ctx d >>= k))
      | .vis (.inr e) k => .vis e fun x => .guard (interp_mrec ctx (k x))
      | .br c k => .br c fun x => .guard (interp_mrec ctx (k x)) := by
  rw [← mk_observe t]
  cases t.observe with
  | ret r =>
    rw [show CTree.mk (.ret r) = (pure r : CTree (D ⊕ₑ E) B R) from ext_observe (by simp),
      interp_mrec_ret]; simp
  | stuck =>
    rw [show CTree.mk .stuck = (.stuck : CTree (D ⊕ₑ E) B R) from ext_observe (by simp),
      interp_mrec_stuck]; simp
  | step q =>
    rw [show CTree.mk (.step q) = q.step from ext_observe (by simp), interp_mrec_step]; simp
  | guard q =>
    rw [show CTree.mk (.guard q) = q.guard from ext_observe (by simp), interp_mrec_guard]; simp
  | vis e k =>
    cases e with
    | inl d =>
      rw [show CTree.mk (.vis (Sum.inl d) k) = .vis (E := D ⊕ₑ E) (Sum.inl d) k from ext_observe (by simp),
        interp_mrec_vis_inl]; simp
    | inr e =>
      rw [show CTree.mk (.vis (Sum.inr e) k) = .vis (E := D ⊕ₑ E) (Sum.inr e) k from ext_observe (by simp),
        interp_mrec_vis_inr]; simp
  | br c k =>
    rw [show CTree.mk (.br c k) = .br c k from ext_observe (by simp), interp_mrec_br]; simp

theorem interp_mrec_bind (t : CTree (D ⊕ₑ E) B R) (k : R → CTree (D ⊕ₑ E) B S) :
    interp_mrec ctx (t >>= k) = interp_mrec ctx t >>= fun x => interp_mrec ctx (k x) := by
  apply equ_iff_eq.1
  let R' (a b : CTree E B S) := ∃ t : CTree (D ⊕ₑ E) B R,
    a = interp_mrec ctx (t >>= k) ∧ b = interp_mrec ctx t >>= fun x => interp_mrec ctx (k x)
  refine equ_coind_upto_bind R' ?_ _ _ ⟨t, rfl, rfl⟩
  rintro _ _ ⟨t, rfl, rfl⟩
  rw [observe_interp_mrec, observe_bind, observe_bind, observe_interp_mrec]
  cases t.observe with
  | ret x =>
    simp only [CTreeF.bind]
    rw [observe_interp_mrec]
    exact EqF.refl (fun a => BindClos.refl a) _
  | stuck => exact .stuck
  | step q =>
    simp only [CTreeF.bind, guard_bind]
    exact .step (BindClos.guard ⟨q, rfl, rfl⟩)
  | guard q =>
    simp only [CTreeF.bind]
    exact .guard (BindClos.of_rel ⟨q, rfl, rfl⟩)
  | vis e g =>
    cases e with
    | inl d =>
      simp only [CTreeF.bind]
      exact .guard (BindClos.of_rel ⟨ctx d >>= g, by rw [bind_assoc], rfl⟩)
    | inr e =>
      simp only [CTreeF.bind, guard_bind]
      exact .vis e fun x => BindClos.guard ⟨g x, rfl, rfl⟩
  | br c g =>
    simp only [CTreeF.bind, guard_bind]
    exact .br c fun x => BindClos.guard ⟨g x, rfl, rfl⟩

theorem mrec_eq (d : D.I) : mrec ctx d = interp_mrec ctx (ctx d) := rfl

end Mrec

section Rec

inductive CallOp (X Y : Type u) where
  | call (x : X)

def callE (X Y : Type u) : Effect.{u} := ⟨CallOp X Y, fun _ => Y⟩

def calling' {X Y : Type u} (f : X → CTree (callE X Y ⊕ₑ E) B Y) :
    (d : (callE X Y).I) → CTree (callE X Y ⊕ₑ E) B ((callE X Y).O d)
  | .call x => f x

def rec {X Y : Type u} (body : X → CTree (callE X Y ⊕ₑ E) B Y) (x : X) : CTree E B Y :=
  mrec (calling' body) (CallOp.call x)

def call {X Y : Type u} (x : X) : CTree (callE X Y ⊕ₑ E) B Y :=
  CTree.trigger (E := callE X Y ⊕ₑ E) (Sum.inl (CallOp.call x))

end Rec

end CTree
