module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.Polytope.Basic

/-! Compare the two hull operators in Mathlib. The definition of a polytope
in `Geometry.Convex.Polytope.Basic` is due to Martin Winter. -/
@[expose] public section

namespace PolytopeReconstruction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open Convexity (ConvexSpace IsModuleConvexSpace)

section
variable [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E]

theorem convexity_iff (s : Set E) : Convexity.IsConvexSet ℝ s ↔ Convex ℝ s :=
  ⟨fun h _ hx _ hy _ _ ha hb hab =>
    by simpa only [Convexity.convexCombPair_eq_sum] using h.convexCombPair_mem hx hy ha hb hab,
   fun h => Convexity.IsConvexSet.of_convexCombPair_mem fun _ _ ha hb hab _ hx _ hy =>
    by simpa only [Convexity.convexCombPair_eq_sum] using h hx hy ha hb hab⟩

theorem hull_eq (s : Set E) : Convexity.convexHull ℝ s = convexHull ℝ s := by
  simp_rw [Convexity.convexHull_eq_iInter, convexHull_eq_iInter, convexity_iff]
end

attribute [local instance] ConvexSpace.ofModule

theorem finite_isPolytope {ι : Type*} [Finite ι] (x : ι → E) :
    Convexity.IsPolytope ℝ (convexHull ℝ (Set.range x)) :=
  by simpa only [hull_eq] using
    Convexity.IsPolytope.convexHull_of_finite (R := ℝ) (Set.finite_range x)

end PolytopeReconstruction
