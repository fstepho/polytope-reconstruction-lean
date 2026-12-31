module

public import PolytopeReconstruction.Data
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The origin lies inside the simplex on the first six common vertices. -/

@[expose] public section

namespace PolytopeReconstruction
open Matrix Filter Topology

/-- Affine barycentric coordinates on the common simplex. -/
private noncomputable def bary (x : Vec) : Fin 6 → ℝ :=
  let a := 1/6 + x 3/3 - x 4/12
  let b := 1/6 - x 3/6 + x 4/6
  let c := 1/6 - x 3/6 - x 4/12
  ![a + (3*x 0 + 4*x 1)/14, b + (3*x 1 + 4*x 2)/14, c + (3*x 2 + 4*x 0)/14,
    a - (3*x 0 + 4*x 2)/14, b - (3*x 1 + 4*x 0)/14, c - (3*x 2 + 4*x 1)/14]

private theorem bary_sum (x : Vec) : ∑ i, bary x i = 1 := by
  simp [bary, Fin.sum_univ_succ]
  ring

private def first : Fin 6 → V := ![0,1,2,3,4,5]

set_option maxHeartbeats 1000000 in
private theorem bary_point (q : Bool) (x : Vec) :
    ∑ i, bary x i • p q (first i) = x := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_succ, bary, first, p, point] <;> ring

private theorem bary_pos : ∀ᶠ x in 𝓝 (0 : Vec), ∀ i, 0 < bary x i := by
  rw [eventually_all]
  intro i
  have hb : Continuous (fun x => bary x i) := by
    fin_cases i <;> simp [bary] <;> fun_prop
  refine continuousAt_const.eventually_lt hb.continuousAt ?_
  fin_cases i <;> norm_num [bary]

theorem inside (q : Bool) : (0 : Vec) ∈ interior (convexHull ℝ (Set.range (p q))) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine bary_pos.mono fun x hx => ?_
  have h := (convex_convexHull ℝ (Set.range (p q))).sum_mem (z := fun i => p q (first i))
    (fun i _ => (hx i).le) (bary_sum x) (fun i _ =>
      subset_convexHull ℝ _ (Set.mem_range_self (first i)))
  rwa [bary_point] at h

end PolytopeReconstruction
