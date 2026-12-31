module

public import PolytopeReconstruction.TenEdges
public import Mathlib.Tactic.Linarith

/-!
Count missing triangles through edges incident with the unique universal vertex.
In P every such edge misses at most two triangles. In Q the edge s a₁ misses
at least three. Neither the edge lengths nor the radii enter the argument.
-/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

/-- Edges for which a triangle in P might fail to exist. -/
private def exceptional (i j : W) : Prop :=
  (i = 1 ∨ i = 5) ∧ (j = 4 ∨ j = 6) ∨ (i = 4 ∨ i = 6) ∧ (j = 1 ∨ j = 5)

private instance (i j : W) : Decidable (exceptional i j) := by
  unfold exceptional
  infer_instance

private def normal (i j : W) : Fin 5 → ℤ :=
  match min i.val j.val, max i.val j.val with
  | 0, 1 => ![293,573,-227,590,-217]
  | 0, 2 => ![1360,425,-182,875,-896]
  | 0, 3 => ![-2,35,6,46,0]
  | 0, 4 => ![3,9,-10,50,-13]
  | 0, 5 => ![1535,852,-315,889,-931]
  | 0, 7 => ![1565,901,-495,1556,-1125]
  | 0, 8 => ![231,637,-281,872,-243]
  | 1, 2 => ![60,45,14,21,-28]
  | 1, 3 => ![235,353,-159,366,-217]
  | 1, 5 => ![256,397,-205,420,-217]
  | 1, 8 => ![460,815,-412,877,-406]
  | 2, 3 => ![73,62,-41,171,-95]
  | 2, 4 => ![36,149,-178,931,-252]
  | 2, 5 => ![802,243,-72,245,-490]
  | 2, 6 => ![40,155,-218,1041,-296]
  | 2, 7 => ![812,253,-156,545,-582]
  | 3, 4 => ![-52,175,-46,553,-84]
  | 3, 5 => ![525,394,-247,427,-455]
  | 3, 7 => ![507,392,-285,537,-485]
  | 3, 8 => ![161,510,-251,1015,-331]
  | 4, 6 => ![28,171,-230,1101,-292]
  | 4, 8 => ![-60,197,-98,723,-124]
  | 5, 7 => ![1002,606,-285,651,-679]
  | 6, 7 => ![68,81,-210,791,-252]
  | 6, 8 => ![-40,139,-146,721,-168]
  | 7, 8 => ![226,399,-253,560,-245]
  | _, _ => 0

private def value (i j k : W) : ℤ :=
  eval10 (normal i j) false k

set_option maxHeartbeats 3000000 in
private theorem cert : ∀ i j : W, 9 ≠ i → 9 ≠ j → i ≠ j → allowed10 i j → ¬exceptional i j →
    value i j 9 = value i j i ∧ value i j 9 = value i j j ∧
      ∀ k, k ≠ 9 → k ≠ i → k ≠ j → value i j k < value i j 9 := by
  decide +kernel

private theorem present (i j : W) (hi : 9 ≠ i) (hj : 9 ≠ j) (hij : i ≠ j)
    (ha : allowed10 i j) (hn : ¬exceptional i j) : triangle10 false 9 i j := by
  refine ⟨hi, hj, hij, fun t => (normal i j t : ℝ), ?_, ?_, fun k hk hki hkj => ?_⟩
  all_goals simp only [← cast_eval10, Int.cast_inj, Int.cast_lt]
  · exact (cert i j hi hj hij ha hn).1
  · exact (cert i j hi hj hij ha hn).2.1
  · exact (cert i j hi hj hij ha hn).2.2 k hk hki hkj

private theorem at_most_two : ∀ i j k l : W,
    exceptional i j → exceptional i k → exceptional i l → j = k ∨ j = l ∨ k = l := by
  decide +kernel

/-- The graph contains the triangle on s, i, j but the polytope lacks that face.
Every old vertex is adjacent to s by `exposed10_iff`. -/
def missing10 (q : Bool) (i j : W) : Prop :=
  9 ≠ i ∧ 9 ≠ j ∧ i ≠ j ∧ exposed10 q i j ∧ ¬triangle10 q 9 i j

private theorem missing_exceptional (i j : W) :
    missing10 false i j → exceptional i j := by
  rintro ⟨hi, hj, hij, he, ht⟩
  exact of_not_not fun hn => ht (present i j hi hj hij ((exposed10_iff _ _ _).mp he) hn)

theorem at_most_two_missing (i j k l : W)
    (hj : missing10 false i j) (hk : missing10 false i k) (hl : missing10 false i l) :
    j = k ∨ j = l ∨ k = l :=
  at_most_two i j k l (missing_exceptional i j hj) (missing_exceptional i k hk)
    (missing_exceptional i l hl)

private theorem evalQ : ∀ (i : W) (j : Fin 5), point10 true i j =
    ![point true 0, point true 1, point true 2, point true 3, point true 4,
      point true 5, point true 6, point true 7, point true 8, ![0,0,0,1,-1]] i j := by
  decide

/-- In Q, no strict supporting normal can expose s, a₁ and any one of
b₁, m₀ or a₂. Substitute the coordinates into the linear conditions. -/
private theorem absent (j : W) (hj : j = 4 ∨ j = 6 ∨ j = 2) :
    ¬triangle10 true 9 1 j := by
  rintro ⟨_, _, _, c, h1, hjc, hl⟩
  rcases hj with rfl | rfl | rfl
  all_goals have h0 := hl 0 (by decide) (by decide) (by decide)
  all_goals have h3 := hl 3 (by decide) (by decide) (by decide)
  all_goals have h5 := hl 5 (by decide) (by decide) (by decide)
  case' inl => have h2 := hl 2 (by decide) (by decide) (by decide)
  case' inr.inl => have h2 := hl 2 (by decide) (by decide) (by decide)
  case' inr.inl => have h7 := hl 7 (by decide) (by decide) (by decide)
  case' inr.inr => have h6 := hl 6 (by decide) (by decide) (by decide)
  all_goals clear hl
  all_goals norm_num [dotProduct, Fin.sum_univ_succ, p10, evalQ, point] at *
  all_goals linarith

theorem three_missing :
    missing10 true 1 4 ∧ missing10 true 1 6 ∧ missing10 true 1 2 := by
  simp [missing10, exposed10_iff, allowed10, absent 4 (by decide), absent 6 (by decide),
    absent 2 (by decide)]

private theorem unique_universal : ∀ i : W, (∀ j, allowed10 i j) → i = 9 := by
  decide

/-- Even after allowing arbitrary relabellings, the two lists cannot
have the same exposed pairs and triples. -/
theorem no_matching_faces (σ : Equiv.Perm W)
    (he : ∀ i j, exposed10 false i j ↔ exposed10 true (σ i) (σ j))
    (ht : ∀ i j k, triangle10 false i j k ↔ triangle10 true (σ i) (σ j) (σ k)) :
    False := by
  have hs : σ 9 = 9 := unique_universal _ <| σ.surjective.forall.mpr fun j =>
    (exposed10_iff _ _ _).mp ((he 9 j).mp ((exposed10_iff _ _ _).mpr (Or.inl rfl)))
  have pull (i j : W) : missing10 true i j → missing10 false (σ.symm i) (σ.symm j) := by
    simp [missing10, he, ht, hs, Equiv.eq_symm_apply]
  have h := at_most_two_missing _ _ _ _ (pull _ _ three_missing.1)
    (pull _ _ three_missing.2.1) (pull _ _ three_missing.2.2)
  simp at h

end PolytopeReconstruction
