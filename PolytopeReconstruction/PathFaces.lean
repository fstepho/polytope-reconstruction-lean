module

public import PolytopeReconstruction.Correction
public import PolytopeReconstruction.Interpolation
public import PolytopeReconstruction.Paths

/-! Edges and the two bounds in Figure 2, using the paths in Figure 1. -/

@[expose] public section

namespace PolytopeReconstruction
open Matrix

/-- None of the three triangles at a₁ on the right of Figure 2 can be exposed. -/
theorem path_obstruction (j : V) (hj : j = 4 ∨ j = 6 ∨ j = 2) :
    ¬triangle10 true 9 1 j.castSucc := by
  rintro ⟨_, _, _, c, h1, hjc, hl⟩
  let f : V → ℝ := fun i => c ⬝ᵥ p10 true 9 - c ⬝ᵥ p true i
  have vals : ∀ i, f i = c ⬝ᵥ p10 true 9 - c ⬝ᵥ p10 true i.castSucc :=
    fun i => congrArg (fun x => c ⬝ᵥ p10 true 9 - c ⬝ᵥ x) (p10_castSucc true i).symm
  have hv : f 1 = 0 := (vals 1).trans (sub_eq_zero.mpr h1)
  have hw : f j = 0 := (vals j).trans (sub_eq_zero.mpr hjc)
  have hp (i : V) (hne : i ≠ 1) (hne' : i ≠ j) : 0 < f i :=
    (vals i).symm ▸ sub_pos.mpr (hl i.castSucc i.castSucc_ne_last
      ((Fin.castSucc_injective _).ne hne) ((Fin.castSucc_injective _).ne hne'))
  have hn (i : V) : 0 ≤ f i :=
    if h : i = 1 then (h ▸ hv.ge) else
    if h' : i = j then (h' ▸ hw.ge) else (hp i h h').le
  have hs : valueAtS f = 0 :=
    (value_at_s true f (c ⬝ᵥ p10 true 9) c (fun _ => rfl)).trans (sub_self _)
  have hj3 : (3 : V) ≠ j :=
    (show ∀ l : V, l = 4 ∨ l = 6 ∨ l = 2 → 3 ≠ l by decide) _ hj
  have pos := three_positive f
    ((crossing_values_iff true f).mpr ⟨c ⬝ᵥ p10 true 9, c, fun _ => rfl⟩) hn hs hv
    (hp 3 (by decide) hj3)
  exact hw.not_gt (hj.elim (fun h => h.symm ▸ pos.1)
    fun h => h.elim (fun e => e.symm ▸ pos.2.1) fun e => e.symm ▸ pos.2.2)

private theorem path_normal {q : Bool} {i j : V} {f : V → ℝ}
    (hf : CrossingValues q f) (he : ExposesPair f i j) :
    ∃ c : Vec, c ⬝ᵥ p10 q i.castSucc = c ⬝ᵥ p10 q j.castSucc ∧
      (∀ k : V, k ≠ i → k ≠ j → c ⬝ᵥ p10 q k.castSucc < c ⬝ᵥ p10 q i.castSucc) ∧
      valueAtS f = c ⬝ᵥ p10 q i.castSucc - c ⬝ᵥ p10 q 9 := by
  obtain ⟨d, c, e⟩ := (crossing_values_iff q f).mp hf
  have vals (k : V) : f k = d - c ⬝ᵥ p10 q k.castSucc := by
    simpa only [p10_castSucc] using e k
  have eq (k : V) (hk : f k = 0) : c ⬝ᵥ p10 q k.castSucc = d :=
    (sub_eq_zero.mp ((vals k).symm.trans hk)).symm
  refine ⟨c, (eq i he.1).trans (eq j he.2.1).symm, fun k hi hj => ?_, ?_⟩
  · exact (sub_pos.mp ((vals k) ▸ (he.2.2 k hi hj) : 0 < d - c ⬝ᵥ p10 q k.castSucc)).trans_eq
      (eq i he.1).symm
  · rw [eq i he.1, value_at_s q f d c e]

/-- The nine-point path cover supplies a supporting functional for every allowed pair. -/
theorem path_edge (q : Bool) (i j : V) (h : allowed i j) : exposed q i j := by
  obtain ⟨_, hf, he⟩ := path_cover q i j h
  obtain ⟨c, hij, hl, _⟩ := path_normal hf he
  exact ⟨c, by simpa only [p10_castSucc] using hij,
    fun k hi hj => by simpa only [p10_castSucc] using hl k hi hj⟩

/-- Raising the value at s preserves every old edge. -/
theorem path_old_edge (q : Bool) (i j : V) (h : allowed i j) :
    exposed10 q i.castSucc j.castSucc := by
  obtain ⟨_, hf, he, hs⟩ :=
    raise_at_s q i j (path_cover q i j h) (positive_path q i j)
  obtain ⟨c, hij, hl, hv⟩ := path_normal hf he
  refine ⟨c, hij, fun k hi hj => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
  · exact hl k (fun e => hi (congrArg Fin.castSucc e)) (fun e => hj (congrArg Fin.castSucc e))
  · exact sub_pos.mp (hs.trans_eq hv)

/-- Correcting a singleton in either direction gives all edges from s. -/
theorem path_new_edge (q : Bool) (i : V) : exposed10 q 9 i.castSucc := by
  obtain ⟨_, hf, he, hs⟩ :=
    zero_at_s q i i (path_cover q i i (Or.inr Iff.rfl)) (positive_path q i i) (negative_path q i)
  obtain ⟨c, _, hl, hv⟩ := path_normal hf he
  have e := sub_eq_zero.mp (hv.symm.trans hs)
  refine ⟨c, e.symm, fun k hk hi => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
  · have ne : k ≠ i := fun h => hi (congrArg Fin.castSucc h)
    exact (hl k ne ne).trans_eq e
  · exact (hk rfl).elim

/-- In P, outside the four possible marks, the corrected function exposes a triangle. -/
theorem path_triangle (i j : V) (hne : i ≠ j) (h : allowed i j) (hm : ¬possibleMark i j) :
    triangle10 false 9 i.castSucc j.castSucc := by
  obtain ⟨_, hf, he, hs⟩ := zero_at_s false i j (path_cover false i j h)
    (positive_path false i j) (negative_path_pair i j hm)
  obtain ⟨c, hij, hl, hv⟩ := path_normal hf he
  have e := sub_eq_zero.mp (hv.symm.trans hs)
  refine ⟨i.castSucc_ne_last.symm, j.castSucc_ne_last.symm, (Fin.castSucc_injective _).ne hne,
    c, e.symm, e.symm.trans hij, fun k hk hi hj => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
  · exact (hl k (fun h => hi (congrArg Fin.castSucc h))
      (fun h => hj (congrArg Fin.castSucc h))).trans_eq e
  · exact (hk rfl).elim

end PolytopeReconstruction
