module

public import PolytopeReconstruction.Values

/-! The twelve paths in Figure 1 and the corrections at the tenth vertex. -/

@[expose] public section

namespace PolytopeReconstruction

open Matrix

/-- 880 times λ⁻ᵏ, clearing the denominators at both endpoints as well. -/
private def flow (q : Bool) (k : Fin 4) : ℤ :=
  if q then 880 / 2 ^ k.val else 880 * 2 ^ k.val

/-- Start at aᵢ, visit k consecutive m's and exit at bᵢ₊ₖ₊₁. -/
private def path (q : Bool) (i : Fin 3) (k : Fin 4) (v : V) : ℤ :=
  if v = a i then 880 / (if q then 11 else 5)
  else if v = b (i + Fin.ofNat 3 k.val + 1) then
    if q then flow q k / 10 else 2 * flow q k / 11
  else if v = m (i + 1) ∧ 1 ≤ k then flow q 1
  else if v = m (i + 2) ∧ 2 ≤ k then flow q 2
  else if v = m i ∧ 3 ≤ k then flow q 3
  else 0

private abbrev Balanced (q : Bool) (w : V → ℤ) : Prop :=
  ∀ i : Fin 3, if q then
    w (m i) + 11 * w (a i) = 2 * w (m (i+1)) + 10 * w (b (i+1))
  else
    2 * w (m i) + 10 * w (a i) = w (m (i+1)) + 11 * w (b (i+1))

private def score (w : V → ℤ) : ℤ :=
  7 * (w 0 + w 3) - 2 * (w 1 + w 4) + (w 2 + w 5)

private theorem cast_balanced {q : Bool} {w : V → ℤ} (h : Balanced q w) :
    CrossingValues q (fun v => (w v : ℝ)) := by
  intro i
  dsimp
  exact_mod_cast h i

private theorem path_spec : ∀ (q : Bool) (i : Fin 3) (k : Fin 4),
    Balanced q (path q i k) ∧ ∀ v, 0 ≤ path q i k v := by
  decide +kernel

private theorem cover_each : ∀ (q : Bool) (x y v : V), allowed x y → v ≠ x → v ≠ y →
    ∃ (i : Fin 3) (k : Fin 4),
      path q i k x = 0 ∧ path q i k y = 0 ∧ 0 < path q i k v := by
  decide +kernel

private theorem sum_balanced (q : Bool) (S : Finset (Fin 3 × Fin 4)) :
    Balanced q (fun v => ∑ p ∈ S, path q p.1 p.2 v) := by
  intro i
  have h (p : Fin 3 × Fin 4) := (path_spec q p.1 p.2).1 i
  cases q <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum,
    ← Finset.sum_add_distrib] at h ⊢
  all_goals exact Finset.sum_congr rfl fun p _ => h p

/-- Sum all paths avoiding the forbidden points. For each remaining point,
`cover_each` checks that at least one summand is positive there. -/
theorem path_cover (q : Bool) (i j : V) (h : allowed i j) :
    ∃ f, CrossingValues q f ∧ ExposesPair f i j := by
  let S := Finset.univ.filter fun p : Fin 3 × Fin 4 =>
    path q p.1 p.2 i = 0 ∧ path q p.1 p.2 j = 0
  refine ⟨_, cast_balanced (sum_balanced q S), ?_, ?_, ?_⟩
  · exact Int.cast_eq_zero.mpr (Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp hp).2.1)
  · exact Int.cast_eq_zero.mpr (Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp hp).2.2)
  intro v hi hj
  obtain ⟨r, k, hri, hrj, hpos⟩ := cover_each q i j v h hi hj
  exact Int.cast_pos.mpr (Finset.sum_pos' (fun p _ => (path_spec q p.1 p.2).2 v)
    ⟨(r, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, hrj⟩, hpos⟩)

/- Equation (5), followed by the extra support in P. Only the two endpoints
contribute to the score. The two paths subtracted have the same value at a₀. -/
private def positive (q : Bool) : Fin 3 → V → ℤ :=
  ![path q 0 0, path q 1 1, path q 2 2]

private def negative (q : Bool) : Fin 2 → V → ℤ :=
  ![path q 1 0, path q 2 1]

private def negativeP : Fin 3 → V → ℤ :=
  ![negative false 0, negative false 1, path false 0 3 - path false 0 0]

private abbrev Correction (q : Bool) (i j : V) (w : V → ℤ) : Prop :=
  Balanced q w ∧ w i = 0 ∧ w j = 0 ∧ ∀ v, 0 ≤ w v

private theorem positive_spec : ∀ (q : Bool) (i j : V),
    ∃ r : Fin 3, Correction q i j (positive q r) ∧ 0 < score (positive q r) := by
  decide +kernel

private theorem negative_spec : ∀ (q : Bool) (i : V),
    ∃ r : Fin 2, Correction q i i (negative q r) ∧ score (negative q r) < 0 := by
  decide +kernel

private theorem negativeP_spec : ∀ i j : V, ¬ possibleMark i j →
    ∃ r : Fin 3, Correction false i j (negativeP r) ∧ score (negativeP r) < 0 := by
  decide +kernel

private theorem cast_correction {q : Bool} {i j : V} {w : V → ℤ}
    (h : Correction q i j w) :
    AvoidsPair (fun v => (w v : ℝ)) i j :=
  ⟨Int.cast_eq_zero.mpr h.2.1, Int.cast_eq_zero.mpr h.2.2.1,
    fun v => Int.cast_nonneg (h.2.2.2 v)⟩

private theorem valueAtS_cast (w : V → ℤ) :
    valueAtS (fun v => (w v : ℝ)) = (score w : ℝ) / 12 := by
  simp [valueAtS, score]

/-- A correction positive at s can miss any two old vertices. -/
theorem positive_path (q : Bool) (i j : V) :
    ∃ f, CrossingValues q f ∧ AvoidsPair f i j ∧ 0 < valueAtS f := by
  obtain ⟨r, h, hpos⟩ := positive_spec q i j
  refine ⟨_, cast_balanced h.1, cast_correction h, ?_⟩
  rw [valueAtS_cast]
  exact div_pos (Int.cast_pos.mpr hpos) (by norm_num)

private theorem of_negative_score {q : Bool} {i j : V} {w : V → ℤ}
    (h : Correction q i j w) (hneg : score w < 0) :
    ∃ f, CrossingValues q f ∧ AvoidsPair f i j ∧ valueAtS f < 0 := by
  refine ⟨_, cast_balanced h.1, cast_correction h, ?_⟩
  rw [valueAtS_cast]
  exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) (by norm_num)

/-- The two negative paths suffice for any one old vertex. -/
theorem negative_path (q : Bool) (i : V) :
    ∃ f, CrossingValues q f ∧ AvoidsPair f i i ∧ valueAtS f < 0 := by
  obtain ⟨_, h, hneg⟩ := negative_spec q i
  exact of_negative_score h hneg

/-- In P the path difference gives a third choice, leaving only the four
possible marks of Figure 2. -/
theorem negative_path_pair (i j : V) (h : ¬ possibleMark i j) :
    ∃ f, CrossingValues false f ∧ AvoidsPair f i j ∧ valueAtS f < 0 := by
  obtain ⟨_, hw, hneg⟩ := negativeP_spec i j h
  exact of_negative_score hw hneg

end PolytopeReconstruction
