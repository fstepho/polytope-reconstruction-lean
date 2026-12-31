module

public import PolytopeReconstruction.Crossings
public import PolytopeReconstruction.TenData

/-! Equations (1) and (4) on values of affine functions. -/
@[expose] public section

namespace PolytopeReconstruction

def CrossingValues (q : Bool) (f : V → ℝ) : Prop :=
  ∀ i : Fin 3, if q then
    f (m i) + 11 * f (a i) = 2 * f (m (i+1)) + 10 * f (b (i+1))
  else
    2 * f (m i) + 10 * f (a i) = f (m (i+1)) + 11 * f (b (i+1))

noncomputable def valueAtS (f : V → ℝ) : ℝ :=
  (7 * (f 0 + f 3) - 2 * (f 1 + f 4) + (f 2 + f 5)) / 12

/-- Positive precisely on the complement of the selected pair, possibly a singleton. -/
def ExposesPair (f : V → ℝ) (i j : V) : Prop :=
  f i = 0 ∧ f j = 0 ∧ ∀ l, l ≠ i → l ≠ j → 0 < f l

/-- A nonnegative correction on the old list which leaves the selected zeros intact. -/
def AvoidsPair (f : V → ℝ) (i j : V) : Prop :=
  f i = 0 ∧ f j = 0 ∧ ∀ l, 0 ≤ f l

/-- The four possible marks on the left of Figure 2, in either order. -/
def possibleMark (i j : V) : Prop :=
  (i = 1 ∨ i = 5) ∧ (j = 4 ∨ j = 6) ∨ (i = 4 ∨ i = 6) ∧ (j = 1 ∨ j = 5)

instance (i j : V) : Decidable (possibleMark i j) :=
  by unfold possibleMark; infer_instance

end PolytopeReconstruction
