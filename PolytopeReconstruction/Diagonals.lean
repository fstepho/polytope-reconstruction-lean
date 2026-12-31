module

public import PolytopeReconstruction.Data

/-!
In P, 2mᵣ + 10aᵣ = mᵣ₊₁ + 11bᵣ₊₁, with indices modulo three.
In Q, mᵣ + 11aᵣ = 2mᵣ₊₁ + 10bᵣ₊₁.
The finite check allows either order of the endpoints on the proposed edge.
-/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

/-- Other endpoints in the cyclic relation between (mᵣ,aᵣ) and (mᵣ₊₁,bᵣ₊₁). -/
private def opposite (i j : V) : V × V :=
  let r : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  if i.val < 3 ∨ j.val < 3 then ![(7,4), (8,5), (6,3)] r
  else ![(8,2), (6,0), (7,1)] r

private theorem crossings : ∀ (q : Bool) (i j : V), allowed i j ∨
    let k := (opposite i j).1
    let l := (opposite i j).2
    k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
      ∃ (a : Fin 12) (b : Fin 3), 0 < a.val ∧ 0 < b.val ∧ ∀ t,
        (a.val : ℤ) * point q i t + (12 - (a.val : ℤ)) * point q j t =
        (b.val : ℤ) * point q k t + (12 - (b.val : ℤ)) * point q l t := by
  decide

private theorem weighted (q : Bool) (i j k l : V) (a b : ℕ) (c : Vec)
    (h : ∀ t, (a : ℤ) * point q i t + (12 - (a : ℤ)) * point q j t =
      (b : ℤ) * point q k t + (12 - (b : ℤ)) * point q l t) :
    (a : ℝ) * (c ⬝ᵥ p q i) + (12 - (a : ℝ)) * (c ⬝ᵥ p q j) =
    (b : ℝ) * (c ⬝ᵥ p q k) + (12 - (b : ℝ)) * (c ⬝ᵥ p q l) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_left_comm (a : ℝ) (c t), mul_left_comm (12 - (a : ℝ)) (c t),
    mul_left_comm (b : ℝ) (c t), mul_left_comm (12 - (b : ℝ)) (c t),
    ← mul_add, ← mul_add]
  refine congrArg (c t * ·) ?_
  simpa [p] using congrArg (Int.cast : ℤ → ℝ) (h t)

theorem only_allowed (q : Bool) (i j : V) : exposed q i j → allowed i j := by
  rintro ⟨c, heq, hlt⟩
  by_contra h
  obtain ⟨hki, hkj, hli, hlj, a, b, _, hb, hw⟩ := (crossings q i j).resolve_left h
  have hcross := weighted q i j _ _ a.val b.val c hw
  rw [← heq] at hcross
  have upper : (b.val : ℝ) < 12 := by exact_mod_cast b.isLt.trans (by decide : 3 < 12)
  have hs := add_lt_add
    (mul_lt_mul_of_pos_left (hlt _ hki hkj) (Nat.cast_pos.mpr hb : (0 : ℝ) < b.val))
    (mul_lt_mul_of_pos_left (hlt _ hli hlj) (sub_pos.mpr upper))
  simp [← hcross, ← add_mul] at hs

end PolytopeReconstruction
