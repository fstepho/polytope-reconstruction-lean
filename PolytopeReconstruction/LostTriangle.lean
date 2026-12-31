module

public import PolytopeReconstruction.Faces
public import PolytopeReconstruction.NineVertices
public import Mathlib.Tactic.Linarith

/-! The triangle of the three fixed vertices is a face on only one side.
The proof here uses a normal and a barycentric identity. -/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

theorem vertices_nine (q : Bool) :
    (convexHull ℝ (Set.range (p q))).extremePoints ℝ = Set.range (p q) :=
  vertices_eq_range fun i =>
    ((nine_vertex_counterexample.1 q).2.2.1 i).imp fun _ h => fun j hj => h.2 j hj hj

/-- The barycentres satisfy 11 ā = 10 b̄ + m̄ in Q. -/
private theorem barycentres :
    (11 : ℝ) • (p true 0 + p true 1 + p true 2) =
      (10 : ℝ) • (p true 3 + p true 4 + p true 5) + (p true 6 + p true 7 + p true 8) := by
  ext i
  fin_cases i <;> norm_num [p, point]

/-- Under the metric-preserving labelling, the same triple of vertices
spans an exposed triangle in P and fails to do so in Q. -/
theorem lost_triangle :
    IsExposed ℝ (convexHull ℝ (Set.range (p false)))
      (convexHull ℝ {p false 0, p false 1, p false 2}) ∧
    ¬ IsExposed ℝ (convexHull ℝ (Set.range (p true)))
      (convexHull ℝ {p true 0, p true 1, p true 2}) := by
  rw [triple_exposed_iff (p_injective false) (vertices_nine false),
    triple_exposed_iff (p_injective true) (vertices_nine true)]
  refine ⟨⟨![1,1,1,0,0], ?_⟩, ?_⟩
  · norm_num [dotProduct, p, point, Fin.sum_univ_succ, Fin.forall_fin_succ]
  rintro ⟨c, h₁, h₂, hs⟩
  have hb := congrArg (dotProduct c) barycentres
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hb
  simp [Fin.forall_fin_succ] at hs
  linarith

end PolytopeReconstruction
