module

public import PolytopeReconstruction.Euclidean
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! No distance-preserving bijection exists between the two Euclidean hulls in
the nine-vertex example for Martin Winter's Conjecture 1.1. -/

@[expose] public section

namespace PolytopeReconstruction

/-- A point dividing a segment in a prescribed ratio is determined by its distances to
the endpoints. No extension of the isometry to the ambient space is assumed. -/
private theorem map_openSegment {A B : Set E5} (f : A ≃ᵢ B) {x y z : A}
    (h : (y : E5) ∈ openSegment ℝ (x : E5) (z : E5)) :
    (f y : E5) ∈ openSegment ℝ (f x : E5) (f z : E5) := by
  rw [openSegment_eq_image_lineMap] at h ⊢
  obtain ⟨r, hr, hy⟩ := h
  have hdist (u v : A) : dist (f u : E5) (f v : E5) = dist (u : E5) (v : E5) := f.dist_eq u v
  refine ⟨r, hr, (eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_).symm⟩
  all_goals simp only [hdist, ← hy, dist_left_lineMap, dist_lineMap_right,
    Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le)]

/-- An isometry between subsets of Euclidean space takes extreme points to extreme points. -/
theorem isometry_extreme {A B : Set E5} (f : A ≃ᵢ B) {x : A}
    (hx : (x : E5) ∈ A.extremePoints ℝ) : (f x : E5) ∈ B.extremePoints ℝ := by
  refine ⟨(f x).property, fun y hy z hz h => ?_⟩
  have hs := map_openSegment f.symm (x := ⟨y, hy⟩) (y := f x) (z := ⟨z, hz⟩) h
  rw [f.symm_apply_apply] at hs
  exact congrArg Subtype.val (f.symm_apply_eq.mp (Subtype.ext
    (hx.2 (f.symm ⟨y, hy⟩).property (f.symm ⟨z, hz⟩).property hs)))

/-- An isometry induces a distance-preserving relabelling of the finite lists of vertices. -/
theorem isometry_induces_permutation {ι : Type} [Finite ι] {x y : ι → E5} {A B : Set E5}
    (f : A ≃ᵢ B) (hx : Function.Injective x)
    (hA : A.extremePoints ℝ = Set.range x) (hB : B.extremePoints ℝ = Set.range y) :
    ∃ σ : Equiv.Perm ι, ∀ i j, dist (x i) (x j) = dist (y (σ i)) (y (σ j)) := by
  have he (i : ι) : x i ∈ A.extremePoints ℝ := hA.symm ▸ Set.mem_range_self i
  let v (i : ι) : A := ⟨x i, (he i).1⟩
  have hm (i : ι) : ∃ j, y j = (f (v i) : E5) :=
    Set.mem_range.mp (hB ▸ isometry_extreme f (x := v i) (he i))
  obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice hm
  have hd₀ (i j : ι) : dist (x i) (x j) = dist (f (v i) : E5) (f (v j) : E5) :=
    (f.dist_eq (v i) (v j)).symm
  have hd (i j : ι) : dist (x i) (x j) = dist (y (σ i)) (y (σ j)) :=
    (hd₀ i j).trans (congrArg₂ dist (hσ i).symm (hσ j).symm)
  have hs : Function.Injective σ := fun i j hij =>
    hx (dist_eq_zero.mp ((hd i j).trans (dist_eq_zero.mpr (congrArg y hij))))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hs), hd⟩

/-- The bijection may move the origin and permute the vertices arbitrarily. -/
theorem nine_no_isometry (vertices : ∀ q : Bool,
    (convexHull ℝ (Set.range (p q))).extremePoints ℝ = Set.range (p q)) :
    IsEmpty (euclideanHull (p false) ≃ᵢ euclideanHull (p true)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨σ, hd⟩ := isometry_induces_permutation f (euclid.injective.comp (p_injective false))
    (euclidean_vertices (vertices false)) (euclidean_vertices (vertices true))
  refine not_congruent σ (fun i j => ?_)
  rw [← dist_sq, ← dist_sq]
  exact congrArg (· ^ 2) (hd i j)

end PolytopeReconstruction
