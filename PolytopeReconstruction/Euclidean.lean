module

public import PolytopeReconstruction.Metric
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The coordinates in `Vec` use the product topology. Measure them with the Euclidean
norm on the same coordinates, avoiding the default supremum norm on functions. -/
@[expose] public section

namespace PolytopeReconstruction

abbrev E5 := EuclideanSpace ℝ (Fin 5)

noncomputable def euclid : Vec ≃L[ℝ] E5 := (EuclideanSpace.equiv (Fin 5) ℝ).symm

theorem norm_sq (x : Vec) : ‖euclid x‖ ^ 2 = sq x := by
  simpa only [sq, dotProduct, pow_two] using! EuclideanSpace.real_norm_sq_eq (euclid x)

theorem dist_sq (x y : Vec) : dist (euclid x) (euclid y) ^ 2 = sq (x - y) := by
  rw [dist_eq_norm, ← map_sub, norm_sq]

theorem norm_eq_of_sq_eq {x y : Vec} (h : sq x = sq y) : ‖euclid x‖ = ‖euclid y‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((norm_sq x).trans (h.trans (norm_sq y).symm))

theorem dist_eq_of_sq_sub_eq {x y z w : Vec} (h : sq (x - y) = sq (z - w)) :
    dist (euclid x) (euclid y) = dist (euclid z) (euclid w) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((dist_sq x y).trans (h.trans (dist_sq z w).symm))

variable {ι : Type} {x : ι → Vec}

noncomputable def euclideanHull (x : ι → Vec) : Set E5 := convexHull ℝ (Set.range (euclid ∘ x))

theorem image_hull (x : ι → Vec) :
    euclid '' convexHull ℝ (Set.range x) = euclideanHull x := by
  rw [euclideanHull, Set.range_comp]
  exact euclid.toLinearMap.image_convexHull _

theorem euclidean_inside (h : (0 : Vec) ∈ interior (convexHull ℝ (Set.range x))) :
    (0 : E5) ∈ interior (euclideanHull x) := by
  rw [← image_hull]
  exact euclid.toHomeomorph.image_interior _ ▸ ⟨0, h, map_zero euclid⟩

theorem euclidean_vertices (h : (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x) :
    (euclideanHull x).extremePoints ℝ = Set.range (euclid ∘ x) := by
  rw [← image_hull, ← image_extremePoints, h, Set.range_comp]

end PolytopeReconstruction
