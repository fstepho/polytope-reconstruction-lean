module

public import PolytopeReconstruction.Data

/-! Metric data and the obstruction to matching all pairwise distances. -/
@[expose] public section

namespace PolytopeReconstruction

noncomputable def sq (x : Vec) : ℝ := x ⬝ᵥ x

private def isq (x : Fin 5 → ℤ) : ℤ := x ⬝ᵥ x

private def total (q : Bool) (i : V) : ℤ :=
  ∑ j : V, isq (point q i - point q j)

private theorem total_separates : ∀ i : V, total false 0 ≠ total true i := by
  decide

private theorem sq_cast (q : Bool) (i : V) :
    sq (p q i) = (isq (point q i) : ℝ) := by
  simp [sq, isq, dotProduct, p]

private theorem sq_sub_cast (q : Bool) (i j : V) :
    sq (p q i - p q j) = (isq (point q i - point q j) : ℝ) := by
  simp [sq, isq, dotProduct, p]

private theorem total_cast (q : Bool) (i : V) :
    (total q i : ℝ) = ∑ j : V, sq (p q i - p q j) := by
  simp [total, sq_sub_cast]

/-- No relabelling can preserve the full distance matrix. -/
theorem not_congruent (σ : Equiv.Perm V) :
    ¬ ∀ i j : V, sq (p false i - p false j) = sq (p true (σ i) - p true (σ j)) := by
  intro h
  apply total_separates (σ 0)
  apply Int.cast_injective (α := ℝ)
  simp only [total_cast, h]
  exact Equiv.sum_comp σ (fun j => sq (p true (σ 0) - p true j))

theorem sq_eq (i : V) : sq (p false i) = sq (p true i) := by
  simp only [sq_cast, Int.cast_inj]
  decide +revert

theorem sq_sub_eq (i j : V) (h : allowed i j) :
    sq (p false i - p false j) = sq (p true i - p true j) := by
  simp only [sq_sub_cast, Int.cast_inj]
  decide +revert

theorem radii_injective (q : Bool) : Function.Injective (fun i => sq (p q i)) := by
  intro i j h
  simp only [sq_cast, Int.cast_inj] at h
  decide +revert

theorem p_injective (q : Bool) : Function.Injective (p q) :=
  fun _ _ h => radii_injective q (congrArg sq h)

/-- Squared radii in the order of the coordinate table. -/
theorem radius_values (q : Bool) (i : V) :
    sq (p q i) = ((![106,53,70,98,85,46,714,861,910] i : ℤ) : ℝ) := by
  simp only [sq_cast, Int.cast_inj]
  decide +revert

/-- The row sums of squared distances used in the formal proof of non-isometry. -/
theorem sum_values :
    (∑ j, sq (p false 0 - p false j)) = ((3939 : ℤ) : ℝ) ∧
    ∀ i, (∑ j, sq (p true i - p true j)) =
      ((![3855,3378,3531,3867,3750,3399,8487,9810,10251] i : ℤ) : ℝ) := by
  simp only [← total_cast, Int.cast_inj]
  decide

end PolytopeReconstruction
