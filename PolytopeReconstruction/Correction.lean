module

public import PolytopeReconstruction.Values
public import Mathlib.Tactic.Linarith

/-! Correcting the value at s and excluding three triangles in Q⁺. -/
@[expose] public section

namespace PolytopeReconstruction

/-- Reach any target t for which the correction coefficient is nonnegative. -/
private theorem correct {q : Bool} {i j : V} {f g : V → ℝ}
    (hf : CrossingValues q f) (ef : ExposesPair f i j)
    (hg : CrossingValues q g) (eg : AvoidsPair g i j)
    (t : ℝ) (hne : valueAtS g ≠ 0) (hc : 0 ≤ (t - valueAtS f) / valueAtS g) :
    ∃ h, CrossingValues q h ∧ ExposesPair h i j ∧ valueAtS h = t := by
  let c := (t - valueAtS f) / valueAtS g
  refine ⟨fun l => f l + c * g l, fun l => ?_, ⟨?_, ?_, fun l hi hj =>
    add_pos_of_pos_of_nonneg (ef.2.2 l hi hj) (mul_nonneg hc (eg.2.2 l))⟩, ?_⟩
  · specialize hf l
    specialize hg l
    cases q <;> simp at hf hg ⊢ <;> linear_combination hf + c * hg
  · simp [ef.1, eg.1]
  · simp [ef.2.1, eg.2.1]
  · calc
      _ = valueAtS f + c * valueAtS g := by unfold valueAtS; ring
      _ = t := by simp [c, div_mul_cancel₀ _ hne]

/-- Keep an old exposed edge by raising the value at s to |f(s)| + 1. -/
theorem raise_at_s (q : Bool) (i j : V)
    (hf : ∃ f, CrossingValues q f ∧ ExposesPair f i j)
    (hp : ∃ f, CrossingValues q f ∧ AvoidsPair f i j ∧ 0 < valueAtS f) :
    ∃ f, CrossingValues q f ∧ ExposesPair f i j ∧ 0 < valueAtS f := by
  obtain ⟨f, hf, ef⟩ := hf
  obtain ⟨g, hg, eg, hpos⟩ := hp
  obtain ⟨h, hh, eh, hs⟩ := correct hf ef hg eg (|valueAtS f| + 1) hpos.ne'
    (div_nonneg (sub_nonneg.mpr (le_add_of_le_of_nonneg (le_abs_self _) zero_le_one)) hpos.le)
  exact ⟨h, hh, eh, hs.symm ▸ add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one⟩

/-- With both signs available, adjoin s to the zero set of a vertex or edge. -/
theorem zero_at_s (q : Bool) (i j : V)
    (hf : ∃ f, CrossingValues q f ∧ ExposesPair f i j)
    (hp : ∃ f, CrossingValues q f ∧ AvoidsPair f i j ∧ 0 < valueAtS f)
    (hn : ∃ f, CrossingValues q f ∧ AvoidsPair f i j ∧ valueAtS f < 0) :
    ∃ f, CrossingValues q f ∧ ExposesPair f i j ∧ valueAtS f = 0 := by
  obtain ⟨f, hf, ef⟩ := hf
  rcases le_total (valueAtS f) 0 with hs | hs
  · obtain ⟨g, hg, eg, hpos⟩ := hp
    exact correct hf ef hg eg 0 hpos.ne' (div_nonneg (sub_nonneg.mpr hs) hpos.le)
  · obtain ⟨g, hg, eg, hneg⟩ := hn
    exact correct hf ef hg eg 0 hneg.ne (div_nonneg_of_nonpos (sub_nonpos.mpr hs) hneg.le)

/-- In Q⁺, a zero at s and a₁ with B₀ positive forces B₁, x₀ and A₂ positive. -/
theorem three_positive (f : V → ℝ) (hf : CrossingValues true f)
    (hn : ∀ i, 0 ≤ f i) (hs : valueAtS f = 0) (ha : f 1 = 0) (hb : 0 < f 3) :
    0 < f 4 ∧ 0 < f 6 ∧ 0 < f 2 := by
  unfold valueAtS at hs
  have hB : 7 * f 0 < 2 * f 4 := by linarith only [hs, ha, hb, hn 2, hn 5]
  have h₀ : f 6 + 11 * f 0 = 2 * f 7 + 10 * f 4 := hf 0
  have h₁ : f 7 + 11 * f 1 = 2 * f 8 + 10 * f 5 := hf 1
  have h₂ : f 8 + 11 * f 2 = 2 * f 6 + 10 * f 3 := hf 2
  have hx : 4 * f 8 < f 6 := by linarith only [h₀, h₁, hB, ha, hn 0, hn 5]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hB, hn 0]
  · linarith only [hx, hn 8]
  · linarith only [hx, h₂, hb, hn 8]

end PolytopeReconstruction
