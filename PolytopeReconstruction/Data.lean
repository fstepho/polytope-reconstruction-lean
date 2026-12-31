module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The two labelled configurations in five real coordinates. -/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

abbrev V := Fin 9
abbrev Vec := Fin 5 → ℝ

/-- In order: the three a, three b, three m. False is P, true is Q. -/
def point (q : Bool) : V → Fin 5 → ℤ :=
  ![![5,-2,-2,3,8], ![-2,5,-2,-4,-2], ![-2,-2,5,1,-6],
    ![-5,2,2,-1,-8], ![2,-5,2,4,6], ![2,2,-5,-3,2],
    if q then ![9,-10,22,7,0] else ![-9,-22,10,7,0],
    if q then ![22,9,-10,0,14] else ![10,-9,-22,0,14],
    if q then ![-10,22,9,-7,-14] else ![-22,10,-9,-7,-14]]

noncomputable def p (q : Bool) (i : V) : Vec := fun k => point q i k

/-- Diagonal included, for singleton faces. -/
def allowed (i j : V) : Prop :=
  i.val % 3 ≠ j.val % 3 ∨ (i.val < 6 ↔ j.val < 6)

instance (i j : V) : Decidable (allowed i j) := by unfold allowed; infer_instance

def exposed (q : Bool) (i j : V) : Prop :=
  ∃ c : Vec, c ⬝ᵥ p q i = c ⬝ᵥ p q j ∧
    ∀ k, k ≠ i → k ≠ j → c ⬝ᵥ p q k < c ⬝ᵥ p q i

end PolytopeReconstruction
