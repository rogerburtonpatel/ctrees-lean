import Qpf
import ITree.Effect

universe u

namespace CTree
open ITree (Effect)

def DepArr.P (E : Effect.{u}) : MvPFunctor.{u} 1 := ⟨E.I, fun e => !![E.O e]⟩

def DepArr (E : Effect.{u}) (X : Type u) : Type u := Σ e : E.I, (E.O e → X)

namespace DepArr

abbrev F' (E : Effect.{u}) := @TypeFun.ofCurried 1 (DepArr E)

def box {E : Effect.{u}} {Γ : TypeVec.{u} 1} (x : F' E Γ) : (P E).Obj Γ :=
  ⟨x.1, fun | .fz, o => x.2 o⟩

def unbox {E : Effect.{u}} {Γ : TypeVec.{u} 1} (x : (P E).Obj Γ) : F' E Γ :=
  ⟨x.1, fun o => x.2 .fz o⟩

instance (E : Effect.{u}) : MvFunctor (F' E) := MvFunctor.ofIsomorphism _ box unbox

instance (E : Effect.{u}) : MvQPF (F' E) :=
  .ofIsomorphism _ box unbox (by
    rintro Γ ⟨e, k⟩
    simp only [box, unbox]
    congr
    funext i o
    cases i
    · rfl
    · rename_i i; cases i)

end DepArr
end CTree
