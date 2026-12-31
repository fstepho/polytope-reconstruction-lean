module

public import PolytopeReconstruction.MissingTriangles
public import PolytopeReconstruction.Interior
public import PolytopeReconstruction.Metric

/-! The two finite configurations for Martin Winter's Question 5.7.
They also preserve all ten radii about a common interior point. -/
@[expose] public section

namespace PolytopeReconstruction

private def isq (x : Fin 5 → ℤ) : ℤ := x ⬝ᵥ x

private theorem sq_cast (q : Bool) (i : W) :
    sq (p10 q i) = (isq (point10 q i) : ℝ) := by
  simp [sq, isq, dotProduct, p10]

private theorem sq_sub_cast (q : Bool) (i j : W) :
    sq (p10 q i - p10 q j) = (isq (point10 q i - point10 q j) : ℝ) := by
  simp [sq, isq, dotProduct, p10]

theorem sq10_eq (i : W) : sq (p10 false i) = sq (p10 true i) := by
  simp only [sq_cast, Int.cast_inj]
  decide +revert

theorem sq10_sub_eq (i j : W) (h : allowed10 i j) :
    sq (p10 false i - p10 false j) = sq (p10 true i - p10 true j) := by
  simp only [sq_sub_cast, Int.cast_inj]
  decide +revert

theorem p10_injective (q : Bool) : Function.Injective (p10 q) := by
  intro i j h
  replace h := congrArg sq h
  simp only [sq_cast, Int.cast_inj] at h
  decide +revert

theorem inside10 (q : Bool) : (0 : Vec) ∈ interior (convexHull ℝ (Set.range (p10 q))) := by
  refine interior_mono (convexHull_mono ?_) (inside q)
  exact Set.range_subset_iff.mpr fun i => ⟨i.castSucc, p10_castSucc q i⟩

/-- The diagonal of `exposed10` records exposed vertices, and the remaining
pairs are precisely the edges. No permutation can identify both those pairs
and the exposed triples. -/
theorem ten_vertex_counterexample :
    (∀ q : Bool, Function.Injective (p10 q) ∧
      (0 : Vec) ∈ interior (convexHull ℝ (Set.range (p10 q))) ∧
      (∀ i, exposed10 q i i) ∧
      (∀ i j, exposed10 q i j ↔ allowed10 i j)) ∧
    (∀ i, sq (p10 false i) = sq (p10 true i)) ∧
    (∀ i j, exposed10 false i j →
      sq (p10 false i - p10 false j) = sq (p10 true i - p10 true j)) ∧
    (∀ σ : Equiv.Perm W,
      (∀ i j, exposed10 false i j ↔ exposed10 true (σ i) (σ j)) →
      (∀ i j k, triangle10 false i j k ↔ triangle10 true (σ i) (σ j) (σ k)) → False) :=
  ⟨fun q => ⟨p10_injective q, inside10 q,
    fun i => (exposed10_iff q i i).mpr (by simp [allowed10]), exposed10_iff q⟩,
    sq10_eq, fun i j h => sq10_sub_eq i j ((exposed10_iff _ _ _).mp h), no_matching_faces⟩

end PolytopeReconstruction
