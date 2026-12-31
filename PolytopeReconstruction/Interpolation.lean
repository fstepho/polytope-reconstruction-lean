module

public import PolytopeReconstruction.Values

/-! Interpolating affine functions on the nine old vertices and evaluating them at s. -/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

/-- The three crossing equations characterize restrictions of affine functions. -/
theorem crossing_values_iff (q : Bool) (f : V → ℝ) :
    CrossingValues q f ↔ ∃ (d : ℝ) (c : Vec), ∀ i, f i = d - c ⬝ᵥ p q i := by
  constructor
  · intro h
    -- Solve on the common simplex a₀,a₁,a₂,b₀,b₁,b₂.
    refine ⟨(f 0 + f 3 + f 1 + f 4 + f 2 + f 5) / 6,
      ![(3 * (f 3 - f 0) + 4 * (f 4 - f 2)) / 14,
        (3 * (f 4 - f 1) + 4 * (f 5 - f 0)) / 14,
        (3 * (f 5 - f 2) + 4 * (f 3 - f 1)) / 14,
        (f 1 + f 4 + f 2 + f 5 - 2 * (f 0 + f 3)) / 6,
        (f 0 + f 3 + f 2 + f 5 - 2 * (f 1 + f 4)) / 12], ?_⟩
    cases q <;>
      simp [CrossingValues, Fin.forall_fin_succ, a, b, m,
        p, point, dotProduct, Fin.sum_univ_succ] at h ⊢ <;> grind only
  · rintro ⟨d, c, hf⟩ i
    have hP := congrArg (c ⬝ᵥ ·) (crossings i).1
    have hQ := congrArg (c ⬝ᵥ ·) (crossings i).2
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hP hQ
    cases q <;> simp [hf] <;> grind only

/-- The extension takes the value prescribed by the affine identity for s. -/
theorem value_at_s (q : Bool) (f : V → ℝ) (d : ℝ) (c : Vec)
    (hf : ∀ i, f i = d - c ⬝ᵥ p q i) : valueAtS f = d - c ⬝ᵥ p10 q 9 := by
  have hs : point10 q 9 = ![0,0,0,1,-1] := rfl
  simp [valueAtS, hf, dotProduct, Fin.sum_univ_succ, p, point, p10, hs]
  ring

/-- Multiplying the three strict inequalities and cancelling the positive product
of the values at the m-vertices gives the necessary bound in the introduction. -/
theorem cycle_cube_lt_one {r : ℝ} {x : Fin 3 → ℝ} (hr : 0 < r) (hx : ∀ i, 0 < x i)
    (h : ∀ i : Fin 3, r * x (i+1) < x i) : r ^ 3 < 1 := by
  apply (mul_lt_mul_iff_left₀ (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2))).mp
  have h01 := mul_lt_mul (h 0) (h 1).le (mul_pos hr (hx 2)) (hx 0).le
  have h012 : r * x 1 * (r * x 2) * (r * x 0) < x 0 * x 1 * x 2 :=
    mul_lt_mul h01 (h 2).le (mul_pos hr (hx 0)) (mul_pos (hx 0) (hx 1)).le
  linarith only [h012]

/-- For the two configurations the product condition is exact. In P the choice xᵢ = 1
gives Bᵢ = 1/11 for every i. -/
theorem triangle_crossing_iff (q : Bool) :
    (∃ f : V → ℝ, CrossingValues q f ∧ (∀ i, f (a i) = 0) ∧
      (∀ i, 0 < f (b i)) ∧ ∀ i, 0 < f (m i)) ↔ (if q then (2 : ℝ) else 1/2)^3 < 1 := by
  constructor
  · rintro ⟨f, hf, ha, hb, hm⟩
    refine cycle_cube_lt_one (x := fun i => f (m i)) ?_ hm ?_
    · positivity
    intro i
    specialize hf i
    cases q <;> simp [ha] at hf ⊢ <;> linarith only [hf, hb (i+1)]
  · cases q <;> norm_num
    refine ⟨![0,0,0,1/11,1/11,1/11,1,1,1], ?_⟩
    norm_num [CrossingValues, Fin.forall_fin_succ, a, b, m]

/-- The triangular face criterion, using the cycle and the affine interpolation. -/
theorem triangle_via_cycle (q : Bool)
    (hv : (convexHull ℝ (Set.range (p q))).extremePoints ℝ = Set.range (p q)) :
    IsExposed ℝ (convexHull ℝ (Set.range (p q)))
      (convexHull ℝ {p q 0, p q 1, p q 2}) ↔ (if q then (2 : ℝ) else 1/2)^3 < 1 := by
  rw [triple_exposed_iff (p_injective q) hv, ← triangle_crossing_iff]
  constructor
  · rintro ⟨c, h1, h2, hc⟩
    refine ⟨fun i => c ⬝ᵥ p q 0 - c ⬝ᵥ p q i,
      (crossing_values_iff q _).mpr ⟨_, c, fun _ => rfl⟩, ?_⟩
    simpa [Fin.forall_fin_succ, a, b, m, sub_eq_zero, sub_pos, ← h1, ← h2, and_assoc] using hc
  · rintro ⟨f, hf, hs⟩
    obtain ⟨d, c, hc⟩ := (crossing_values_iff q f).mp hf
    refine ⟨c, ?_⟩
    simp [Fin.forall_fin_succ, a, b, m, hc, sub_eq_zero, sub_pos] at hs ⊢
    grind only

end PolytopeReconstruction
