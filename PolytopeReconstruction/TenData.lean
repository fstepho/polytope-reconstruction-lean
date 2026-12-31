module

public import PolytopeReconstruction.Data

/-!
The ten-vertex configurations for Martin Winter's Question 5.7.
The point s (label 9) is appended directly to the two original lists.
-/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

abbrev W := Fin 10

def point10 (q : Bool) : W → Fin 5 → ℤ :=
  Fin.lastCases ![0,0,0,1,-1] (point q)

noncomputable def p10 (q : Bool) (i : W) : Vec := fun k => point10 q i k

/-- As in `allowed`, include the diagonal to handle singletons. -/
def allowed10 (i j : W) : Prop :=
  i = 9 ∨ j = 9 ∨ i.val % 3 ≠ j.val % 3 ∨ (i.val < 6 ↔ j.val < 6)

instance (i j : W) : Decidable (allowed10 i j) := by unfold allowed10; infer_instance

def exposed10 (q : Bool) (i j : W) : Prop :=
  ∃ c : Vec, c ⬝ᵥ p10 q i = c ⬝ᵥ p10 q j ∧
    ∀ k, k ≠ i → k ≠ j → c ⬝ᵥ p10 q k < c ⬝ᵥ p10 q i

def triangle10 (q : Bool) (i j k : W) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ c : Vec, c ⬝ᵥ p10 q i = c ⬝ᵥ p10 q j ∧ c ⬝ᵥ p10 q i = c ⬝ᵥ p10 q k ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → c ⬝ᵥ p10 q l < c ⬝ᵥ p10 q i

theorem p10_castSucc (q : Bool) (i : V) : p10 q i.castSucc = p q i := by
  unfold p10 point10 p
  rw [Fin.lastCases_castSucc]

/-- The integer score used to certify supporting hyperplanes. -/
def eval10 (n : Fin 5 → ℤ) (q : Bool) (i : W) : ℤ :=
  let v := point10 q i
  n 0 * v 0 + n 1 * v 1 + n 2 * v 2 + n 3 * v 3 + n 4 * v 4

theorem cast_eval10 (n : Fin 5 → ℤ) (q : Bool) (i : W) :
    (eval10 n q i : ℝ) = (fun t => (n t : ℝ)) ⬝ᵥ p10 q i := by
  simp [eval10, p10, dotProduct, Fin.sum_univ_succ, add_assoc]

end PolytopeReconstruction
