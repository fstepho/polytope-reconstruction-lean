module

public import PolytopeReconstruction.Interior
public import PolytopeReconstruction.Edges
public import PolytopeReconstruction.Diagonals
public import PolytopeReconstruction.Metric

/-! Martin Winter's Conjecture 1.1 (IMRN 2024). Finite data for the first example. -/
@[expose] public section

namespace PolytopeReconstruction

theorem nine_vertex_counterexample :
    (∀ q : Bool, Function.Injective (p q) ∧
      (0 : Vec) ∈ interior (convexHull ℝ (Set.range (p q))) ∧
      (∀ i, exposed q i i) ∧
      (∀ i j, exposed q i j ↔ allowed i j)) ∧
    (∀ i, sq (p false i) = sq (p true i)) ∧
    (∀ i j, exposed false i j →
      sq (p false i - p false j) = sq (p true i - p true j)) ∧
    (∀ σ : Equiv.Perm V, ¬ ∀ i j : V,
      sq (p false i - p false j) = sq (p true (σ i) - p true (σ j))) :=
  ⟨fun q => ⟨p_injective q, inside q, fun i => expose_allowed q i i (Or.inr Iff.rfl),
    fun i j => ⟨only_allowed q i j, expose_allowed q i j⟩⟩,
    sq_eq, fun i j h => sq_sub_eq i j (only_allowed false i j h), not_congruent⟩

end PolytopeReconstruction
