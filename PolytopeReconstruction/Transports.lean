module

public import PolytopeReconstruction.Euclidean
public import Mathlib.Analysis.Convex.Exposed

/-! Transporting exposed faces, their inclusion order and the edge criterion
from coordinate space to Euclidean space. -/

@[expose] public section

namespace PolytopeReconstruction

private theorem image_isExposed {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) {K F : Set A}
    (h : IsExposed ℝ K F) : IsExposed ℝ (e '' K) (e '' F) := by
  intro hne
  obtain ⟨l, rfl⟩ := h (Set.image_nonempty.mp hne)
  refine ⟨l.comp e.symm.toContinuousLinearMap, Set.ext (e.surjective.forall.mpr fun x => ?_)⟩
  simp

section
variable {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (e : A ≃L[ℝ] B)

theorem image_exposed_iff {K F : Set A} :
    IsExposed ℝ (e '' K) (e '' F) ↔ IsExposed ℝ K F := by
  refine ⟨fun h => ?_, image_isExposed e⟩
  simpa [Set.image_image] using image_isExposed e.symm h

/-- This includes the empty face and the hull itself. -/
noncomputable def image_face_order (K : Set A) :
    {F : Set A // IsExposed ℝ K F} ≃o {F : Set B // IsExposed ℝ (e '' K) F} where
  toEquiv := e.toLinearEquiv.toEquiv.setCongr.subtypeEquiv
    (fun _ => (image_exposed_iff e).symm)
  map_rel_iff' := Set.image_subset_image_iff e.injective
end

noncomputable def euclidean_face_order (K : Set Vec) :
    {F : Set Vec // IsExposed ℝ K F} ≃o {F : Set E5 // IsExposed ℝ (euclid '' K) F} :=
  image_face_order euclid K

theorem euclidean_subhull_iff {ι : Type} (x : ι → Vec) (s : Set ι) :
    IsExposed ℝ (euclideanHull x) (convexHull ℝ ((euclid ∘ x) '' s)) ↔
      IsExposed ℝ (convexHull ℝ (Set.range x)) (convexHull ℝ (x '' s)) := by
  have hs : euclid '' convexHull ℝ (x '' s) = convexHull ℝ (euclid '' (x '' s)) :=
    euclid.toLinearMap.image_convexHull _
  rw [Set.image_comp, ← hs, ← image_hull, image_exposed_iff]

theorem euclidean_edge_iff {ι : Type} (x : ι → Vec) (i j : ι) :
    IsExposed ℝ (euclideanHull x) (segment ℝ (euclid (x i)) (euclid (x j))) ↔
      IsExposed ℝ (convexHull ℝ (Set.range x)) (segment ℝ (x i) (x j)) := by
  simpa using euclidean_subhull_iff x {i, j}

end PolytopeReconstruction
