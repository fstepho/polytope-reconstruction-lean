module

public import PolytopeReconstruction.TenVertices
public import PolytopeReconstruction.FaceLattice

/-! The obstruction from the missing triangles rules out an order isomorphism
between the full face lattices of the Euclidean polytopes. -/
@[expose] public section

namespace PolytopeReconstruction

theorem vertices_ten (q : Bool) :
    (convexHull ℝ (Set.range (p10 q))).extremePoints ℝ = Set.range (p10 q) :=
  vertices_eq_range fun i =>
    ((ten_vertex_counterexample.1 q).2.2.1 i).imp fun _ h => fun j hj => h.2 j hj hj

private theorem pair_iff (q : Bool) (i j : W) :
    {i, j} ∈ faceSets (p10 q) ↔ exposed10 q i j := by
  simpa [faceSets, exposed10] using
    segment_exposed_iff (p10_injective q) (vertices_ten q) i j

private theorem singleton_face (q : Bool) (i : W) : {i} ∈ faceSets (p10 q) := by
  simpa using (pair_iff q i i).mpr ((ten_vertex_counterexample.1 q).2.2.1 i)

private theorem triple_iff (q : Bool) (i j k : W) :
    triangle10 q i j k ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ {i, j, k} ∈ faceSets (p10 q) := by
  simp [faceSets, triangle10, triple_exposed_iff (p10_injective q) (vertices_ten q)]

theorem ten_no_order_iso :
    IsEmpty (FacePoset (euclideanHull (p10 false)) ≃o FacePoset (euclideanHull (p10 true))) := by
  refine ⟨fun e => ?_⟩
  let f q := face_order (p10_injective q) (vertices_ten q)
  obtain ⟨σ, hσ⟩ := induced_permutation (((f false).trans e).trans (f true).symm)
    (empty_face _) (singleton_face false) (singleton_face true)
  exact no_matching_faces σ
    (fun i j => by simpa only [Set.image_insert_eq, Set.image_singleton, pair_iff] using hσ {i, j})
    (fun i j k => by simp [triple_iff, hσ])

end PolytopeReconstruction
