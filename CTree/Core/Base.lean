import CTree.Core.DepArr

universe u w w'

namespace CTree
open ITree (Effect)
open scoped MvFunctor TypeVec

inductive CTreeF (E B : Effect.{u}) (R : Type u) (X : Type w) : Type (max u w) where
  | ret (r : R)
  | stuck
  | step (t : X)
  | guard (t : X)
  | vis (e : E.I) (k : E.O e → X)
  | br (c : B.I) (k : B.O c → X)

codata CTree (E : Effect.{u}) (B : Effect.{u}) R where
  | ret (r : R)
  | stuck
  | step (t : CTree E B R)
  | guard (t : CTree E B R)
  | visP (v : DepArr E (CTree E B R))
  | brP (b : DepArr B (CTree E B R))

variable {E B : Effect.{u}}

namespace CTreeF

variable {R R' : Type u} {X : Type w} {Y : Type w'}

def map (f : R → R') (g : X → Y) : CTreeF E B R X → CTreeF E B R' Y
  | .ret r => .ret (f r)
  | .stuck => .stuck
  | .step t => .step (g t)
  | .guard t => .guard (g t)
  | .vis e k => .vis e fun x => g (k x)
  | .br c k => .br c fun x => g (k x)

inductive Rel (RR : R → R' → Prop) (r : X → Y → Prop) : CTreeF E B R X → CTreeF E B R' Y → Prop
  | ret {a b} : RR a b → Rel RR r (.ret a) (.ret b)
  | stuck : Rel RR r .stuck .stuck
  | step {t u} : r t u → Rel RR r (.step t) (.step u)
  | guard {t u} : r t u → Rel RR r (.guard t) (.guard u)
  | vis (e : E.I) {k k'} : (∀ x, r (k x) (k' x)) → Rel RR r (.vis e k) (.vis e k')
  | br (c : B.I) {k k'} : (∀ x, r (k x) (k' x)) → Rel RR r (.br c k) (.br c k')

end CTreeF

section Bridge

def toBase {Γ : TypeVec.{u} 2} : CTreeF E B (Γ 1) (Γ 0) → CTree.Base.Uncurried E B Γ
  | .ret r => CTree.Shape.ret r
  | .stuck => CTree.Shape.stuck
  | .step t => CTree.Shape.step t
  | .guard t => CTree.Shape.guard t
  | .vis e k => CTree.Shape.visP (⟨e, k⟩ : DepArr E (Γ 0))
  | .br c k => CTree.Shape.brP (⟨c, k⟩ : DepArr B (Γ 0))

def ofBase {Γ : TypeVec.{u} 2} (x : CTree.Base.Uncurried E B Γ) : CTreeF E B (Γ 1) (Γ 0) :=
  match (x : CTree.Shape (Γ 1) (Γ 0) (DepArr E (Γ 0)) (DepArr B (Γ 0))) with
  | .ret r => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .visP ⟨e, k⟩ => .vis e k
  | .brP ⟨c, k⟩ => .br c k

theorem ofBase_toBase {Γ : TypeVec.{u} 2} (x : CTreeF E B (Γ 1) (Γ 0)) : ofBase (toBase x) = x := by
  cases x <;> rfl

theorem toBase_ofBase {Γ : TypeVec.{u} 2} (x : CTree.Base.Uncurried E B Γ) : toBase (ofBase x) = x := by
  change CTree.Shape (Γ 1) (Γ 0) (DepArr E (Γ 0)) (DepArr B (Γ 0)) at x
  rcases x with _ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

theorem map_toBase {Γ Γ' : TypeVec.{u} 2} (f : Γ ⟹ Γ') (x : CTreeF E B (Γ 1) (Γ 0)) :
    f <$$> (toBase x : CTree.Base.Uncurried E B Γ) = toBase (CTreeF.map (f 1) (f 0) x) := by
  cases x <;> rfl

end Bridge

variable {R : Type u}

abbrev Idx (R : Type u) : TypeVec.{u} 1 := Vec.reverse (Vec.append1 Vec.nil R)

abbrev Γ (R X : Type u) : TypeVec.{u} 2 := TypeVec.append1 (Idx R) X

def CTree.observe (t : CTree E B R) : CTreeF E B R (CTree E B R) :=
  ofBase (Γ := Γ R (CTree E B R)) (MvQPF.Cofix.dest t)

def CTree.mk (x : CTreeF E B R (CTree E B R)) : CTree E B R :=
  MvQPF.Cofix.mk (toBase (Γ := Γ R (CTree E B R)) x)

def CTree.corec {β : Type u} (f : β → CTreeF E B R β) : β → CTree E B R :=
  MvQPF.Cofix.corec (F := CTree.Base.Uncurried E B) (α := Idx R) fun b => toBase (Γ := Γ R β) (f b)

open CTree

@[simp] theorem observe_mk (x : CTreeF E B R (CTree E B R)) : observe (mk x) = x := by
  unfold observe mk
  erw [MvQPF.Cofix.dest_mk]
  exact ofBase_toBase (Γ := Γ R (CTree E B R)) x

@[simp] theorem mk_observe (t : CTree E B R) : mk (observe t) = t := by
  unfold observe mk
  have h := toBase_ofBase (E := E) (B := B) (Γ := Γ R (CTree E B R)) (MvQPF.Cofix.dest t)
  erw [h]
  exact MvQPF.Cofix.mk_dest t

theorem observe_corec {β : Type u} (f : β → CTreeF E B R β) (b : β) :
    observe (corec f b) = CTreeF.map id (corec f) (f b) := by
  have h1 : MvQPF.Cofix.dest (corec f b) =
      (TypeVec.appendFun (TypeVec.id (α := Idx R)) (corec f)) <$$> toBase (E := E) (B := B) (Γ := Γ R β) (f b) :=
    MvQPF.Cofix.dest_corec _ _
  have h2 := map_toBase (E := E) (B := B) (Γ := Γ R β) (Γ' := Γ R (CTree E B R))
    (TypeVec.appendFun (TypeVec.id (α := Idx R)) (corec f)) (f b)
  unfold observe
  rw [h1, h2]
  rw [ofBase_toBase]
  rfl

theorem dest_eq_toBase (t : CTree E B R) :
    MvQPF.Cofix.dest t = toBase (E := E) (B := B) (Γ := Γ R (CTree E B R)) (observe t) :=
  (toBase_ofBase _).symm

theorem liftR_of_rel {r : CTree E B R → CTree E B R → Prop} {a b : CTreeF E B R (CTree E B R)}
    (hr : CTreeF.Rel Eq r a b) :
    MvFunctor.LiftR (F := CTree.Base.Uncurried E B) (α := Γ R (CTree E B R))
      (TypeVec.RelLast (Idx R) r) (toBase a) (toBase b) := by
  let Γ' : TypeVec.{u} 2 := fun i => {p : Γ R (CTree E B R) i × Γ R (CTree E B R) i //
    TypeVec.RelLast (Idx R) r p.1 p.2}
  cases hr with
  | ret hab =>
    exact ⟨toBase (Γ := Γ') (.ret ⟨(_, _), hab⟩), map_toBase _ _, map_toBase _ _⟩
  | stuck =>
    exact ⟨toBase (Γ := Γ') .stuck, map_toBase _ _, map_toBase _ _⟩
  | step hab =>
    exact ⟨toBase (Γ := Γ') (.step ⟨(_, _), hab⟩), map_toBase _ _, map_toBase _ _⟩
  | guard hab =>
    exact ⟨toBase (Γ := Γ') (.guard ⟨(_, _), hab⟩), map_toBase _ _, map_toBase _ _⟩
  | vis e hk =>
    exact ⟨toBase (Γ := Γ') (.vis e fun o => ⟨(_, _), hk o⟩), map_toBase _ _, map_toBase _ _⟩
  | br c hk =>
    exact ⟨toBase (Γ := Γ') (.br c fun o => ⟨(_, _), hk o⟩), map_toBase _ _, map_toBase _ _⟩

theorem bisim (r : CTree E B R → CTree E B R → Prop)
    (h : ∀ t u, r t u → CTreeF.Rel Eq r (observe t) (observe u)) {t u : CTree E B R} (htu : r t u) :
    t = u := by
  refine MvQPF.Cofix.bisim (F := CTree.Base.Uncurried E B) (α := Idx R) r ?_ t u htu
  intro x y hxy
  rw [dest_eq_toBase x, dest_eq_toBase y]
  exact liftR_of_rel (h x y hxy)

theorem observe_injective {t u : CTree E B R} (h : observe t = observe u) : t = u := by
  rw [← mk_observe t, ← mk_observe u, h]

theorem CTreeF.rel_refl {X : Type w} {r : X → X → Prop} (hr : ∀ x, r x x) (o : CTreeF E B R X) :
    CTreeF.Rel Eq r o o := by
  cases o with
  | ret => exact .ret rfl
  | stuck => exact .stuck
  | step => exact .step (hr _)
  | guard => exact .guard (hr _)
  | vis e k => exact .vis e fun _ => hr _
  | br c k => exact .br c fun _ => hr _

theorem CTreeF.rel_map_map {X : Type w} {Y Z : Type w'} {r : Y → Z → Prop} (F : X → Y) (G : X → Z)
    (h : ∀ x, r (F x) (G x)) (o : CTreeF E B R X) :
    CTreeF.Rel Eq r (CTreeF.map id F o) (CTreeF.map id G o) := by
  cases o with
  | ret => exact .ret rfl
  | stuck => exact .stuck
  | step => exact .step (h _)
  | guard => exact .guard (h _)
  | vis e k => exact .vis e fun _ => h _
  | br c k => exact .br c fun _ => h _

@[simp] theorem CTreeF.map_id_id {X : Type w} (o : CTreeF E B R X) : CTreeF.map id id o = o := by
  cases o <;> rfl

theorem bisim_upto_eq (r : CTree E B R → CTree E B R → Prop)
    (h : ∀ t u, r t u → CTreeF.Rel Eq (fun a b => a = b ∨ r a b) (observe t) (observe u))
    {t u : CTree E B R} (htu : r t u) : t = u :=
  bisim (fun a b => a = b ∨ r a b)
    (by
      rintro a b (rfl | hab)
      · exact CTreeF.rel_refl (fun _ => .inl rfl) _
      · exact h a b hab)
    (.inr htu)

theorem corec_unique {β : Type u} (f : β → CTreeF E B R β) (g : β → CTree E B R)
    (hg : ∀ b, observe (g b) = CTreeF.map id g (f b)) (b : β) : corec f b = g b :=
  bisim (fun t u => ∃ b, t = corec f b ∧ u = g b)
    (by
      rintro _ _ ⟨b, rfl, rfl⟩
      rw [observe_corec, hg]
      exact CTreeF.rel_map_map _ _ (fun x => ⟨x, rfl, rfl⟩) _)
    ⟨b, rfl, rfl⟩

def CTree.vis (e : E.I) (k : E.O e → CTree E B R) : CTree E B R := .visP ⟨e, k⟩

def CTree.br (c : B.I) (k : B.O c → CTree E B R) : CTree E B R := .brP ⟨c, k⟩

@[simp] theorem observe_ret (r : R) : (CTree.ret r : CTree E B R).observe = .ret r :=
  observe_mk (.ret r)
@[simp] theorem observe_stuck : (CTree.stuck : CTree E B R).observe = .stuck := observe_mk .stuck
@[simp] theorem observe_step (t : CTree E B R) : t.step.observe = .step t := observe_mk (.step t)
@[simp] theorem observe_guard (t : CTree E B R) : t.guard.observe = .guard t := observe_mk (.guard t)
@[simp] theorem observe_vis (e : E.I) (k : E.O e → CTree E B R) :
    (CTree.vis e k).observe = .vis e k := observe_mk (.vis e k)
@[simp] theorem observe_br (c : B.I) (k : B.O c → CTree E B R) :
    (CTree.br c k).observe = .br c k := observe_mk (.br c k)
attribute [irreducible] CTree.observe CTree.mk CTree.corec

end CTree
