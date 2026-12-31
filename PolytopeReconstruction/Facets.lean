module

public import PolytopeReconstruction.Interpolation
public import PolytopeReconstruction.LostTriangle

/-!
# The nine common facets and the three exchanged facets

A support records the strictly positive values of a nonnegative affine
function. Its complement consists of the labels on the exposed face.
-/

@[expose] public section

namespace PolytopeReconstruction
open Matrix

/-- For k = 0,1,2 take the path from aᵢ through k consecutive m's to bᵢ₊ₖ₊₁.
For k = 3 take all three m's with bᵢ₊₁ in P or aᵢ in Q. -/
def facetSupport (q : Bool) (i : Fin 3) (k : Fin 4) : Set V :=
  {v | (v = a i ∧ (k < 3 ∨ q = true)) ∨
       (v = b (i + Fin.ofNat 3 k.val + 1) ∧ (k < 3 ∨ q = false)) ∨
       (v = m (i+1) ∧ 1 ≤ k) ∨ (v = m (i+2) ∧ 2 ≤ k) ∨ (v = m i ∧ k = 3)}

instance (q : Bool) (i : Fin 3) (k : Fin 4) (v : V) :
    Decidable (v ∈ facetSupport q i k) := by
  simp only [facetSupport, Set.mem_ofPred]
  infer_instance

/-- The path values scaled to give integer weights. In column 3 the
three m-values are 44 times the cyclic triple (1, λ², λ). -/
def facetWeight (q : Bool) (i : Fin 3) (k : Fin 4) (v : V) : ℤ :=
  if v = a i then (if q then ![40,40,40,28] else ![88,88,88,0]) k
  else if v = b (i + Fin.ofNat 3 k.val + 1) then
    (if q then ![44,22,11,0] else ![80,160,320,7]) k
  else if v = m (i+1) then (if q then ![0,220,220,176] else ![0,880,880,11]) k
  else if v = m (i+2) then (if q then ![0,0,110,88] else ![0,0,1760,22]) k
  else if v = m i ∧ k = 3 then 44
  else 0

private abbrev Balanced (q : Bool) (w : V → ℤ) : Prop :=
  ∀ i : Fin 3, if q then
    w (m i) + 11 * w (a i) = 2 * w (m (i+1)) + 10 * w (b (i+1))
  else
    2 * w (m i) + 10 * w (a i) = w (m (i+1)) + 11 * w (b (i+1))

private theorem weights : ∀ (q : Bool) (i : Fin 3) (k : Fin 4),
    Balanced q (facetWeight q i k) ∧ (∀ v, 0 ≤ facetWeight q i k v) ∧
      ∀ v, 0 < facetWeight q i k v ↔ v ∈ facetSupport q i k := by
  decide +kernel

/-- Witness all twelve supports on each list by nonnegative affine values. -/
theorem facet_weight_spec (q : Bool) (i : Fin 3) (k : Fin 4) :
    CrossingValues q (fun v => (facetWeight q i k v : ℝ)) ∧
      (∀ v, 0 ≤ facetWeight q i k v) ∧ ∀ v, 0 < facetWeight q i k v ↔ v ∈ facetSupport q i k := by
  refine ⟨fun j => ?_, (weights q i k).2⟩
  dsimp
  exact_mod_cast (weights q i k).1 j

/-- The twelve supports are distinct, and none contains another. -/
theorem facet_antichain : ∀ (q : Bool) (i j : Fin 3) (k l : Fin 4),
    (∀ v, v ∈ facetSupport q i k → v ∈ facetSupport q j l) → i = j ∧ k = l := by
  decide +kernel

end PolytopeReconstruction
