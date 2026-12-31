module

public import PolytopeReconstruction.Correction
public import PolytopeReconstruction.Facets
public import PolytopeReconstruction.MissingTriangles
public import PolytopeReconstruction.Paths
public import PolytopeReconstruction.TenFaces

/-! The exact graphs of missing triangles through s in Figure 2. -/
@[expose] public section

namespace PolytopeReconstruction

open Matrix

/-- Write each edge with the smaller label first. The fourth edge changes
from b₁b₂ in P⁺ to a₁a₂ in Q⁺. -/
def markedEdges (q : Bool) : Finset (V × V) :=
  {(1, 4), (1, 6), (5, 6), if q then (1, 2) else (4, 5)}

theorem marked_edges_ordered : ∀ (q : Bool) (i j : V),
    (i, j) ∈ markedEdges q → i < j ∧ allowed i j := by
  decide +kernel

private theorem endpoints : ∀ (q : Bool) (i j : V),
    ((i, j) ∈ markedEdges q ∨ (j, i) ∈ markedEdges q) →
      i ≠ j ∧ allowed i j ∧ 3 ≠ i ∧ 3 ≠ j := by
  decide +kernel

/-- For each k exactly one of the three facet functions is negative at s.
The exceptional index in the last column picks b₁ in P and a₁ in Q. -/
def negativeRow (q : Bool) : Fin 4 → Fin 3 :=
  ![1, 2, 1, if q then 1 else 0]

private def facetScore (w : V → ℤ) : ℤ :=
  7 * (w 0 + w 3) - 2 * (w 1 + w 4) + (w 2 + w 5)

private theorem scores : ∀ (q : Bool) (r : Fin 3) (k : Fin 4),
    if r = negativeRow q k then facetScore (facetWeight q r k) < 0
    else 0 < facetScore (facetWeight q r k) := by
  decide +kernel

theorem facet_sign (q : Bool) (r : Fin 3) (k : Fin 4) :
    let t := valueAtS (fun v => (facetWeight q r k v : ℝ))
    if r = negativeRow q k then t < 0 else 0 < t := by
  have e (w : V → ℤ) : valueAtS (fun v => (w v : ℝ)) = (facetScore w : ℝ) / 12 := by
    simp [valueAtS, facetScore]
  simpa [e, div_lt_iff₀, lt_div_iff₀] using scores q r k

theorem marked_iff_hits : ∀ (q : Bool) (i j : V),
    ((i, j) ∈ markedEdges q ∨ (j, i) ∈ markedEdges q) ↔
      ∀ k, i ∈ facetSupport q (negativeRow q k) k ∨ j ∈ facetSupport q (negativeRow q k) k := by
  decide +kernel

private theorem triangle_iff_values (q : Bool) (i j : V) (hne : i ≠ j) :
    triangle10 q 9 i.castSucc j.castSucc ↔
      ∃ f, CrossingValues q f ∧ ExposesPair f i j ∧ valueAtS f = 0 := by
  have ne (l : V) : l.castSucc ≠ (9 : W) := l.castSucc_ne_last
  simp [triangle10, Fin.forall_iff_castSucc (n := 9), (ne i).symm, (ne j).symm, ne,
    p10_castSucc, hne]
  refine ⟨fun ⟨c, hi, hj, h⟩ => ⟨fun l => c ⬝ᵥ p10 q 9 - c ⬝ᵥ p q l,
    (crossing_values_iff q _).mpr ⟨_, c, fun _ => rfl⟩,
    ⟨sub_eq_zero.mpr hi, sub_eq_zero.mpr hj, fun l hli hlj => sub_pos.mpr (h l hli hlj)⟩,
    (value_at_s q _ (c ⬝ᵥ p10 q 9) c (fun _ => rfl)).trans (sub_self _)⟩, ?_⟩
  rintro ⟨f, hf, he, hs⟩
  obtain ⟨d, c, e⟩ := (crossing_values_iff q f).mp hf
  have h := sub_eq_zero.mp ((value_at_s q f d c e).symm.trans hs)
  exact ⟨c, by simpa [ExposesPair, e, h, sub_pos, sub_eq_zero] using he⟩

/- The converse to the correction argument. For a displayed mark neither
endpoint is b₀, so a function exposing the triangle would be positive at b₀.
Solve the resulting linear systems directly, using the three crossings. -/
private theorem forced (q : Bool) (i j : V)
    (hm : (i, j) ∈ markedEdges q ∨ (j, i) ∈ markedEdges q)
    (f : V → ℝ) (hf : CrossingValues q f) (hn : ∀ l, 0 ≤ f l)
    (hi : f i = 0) (hj : f j = 0) (hp : 0 < f 3) (hs : valueAtS f = 0) :
    False := by
  cases q <;> simp [markedEdges, valueAtS, CrossingValues, Fin.forall_fin_succ,
    a, b, m] at hm hf hs hn
  all_goals grind only

/- A pair off the list misses the support of a facet function negative at s. -/
private theorem negative_facet (q : Bool) (i j : V)
    (h : ¬ ((i, j) ∈ markedEdges q ∨ (j, i) ∈ markedEdges q)) :
    ∃ f, CrossingValues q f ∧ AvoidsPair f i j ∧ valueAtS f < 0 := by
  obtain ⟨k, hmiss⟩ := not_forall.mp (mt (marked_iff_hits q i j).mpr h)
  obtain ⟨hf, hn, hp⟩ := facet_weight_spec q (negativeRow q k) k
  have zero (v : V) (hv : v ∉ facetSupport q (negativeRow q k) k) :
      (facetWeight q (negativeRow q k) k v : ℝ) = 0 :=
    Int.cast_eq_zero.mpr (le_antisymm (le_of_not_gt (mt (hp v).mp hv)) (hn v))
  exact ⟨_, hf, ⟨zero i (mt Or.inl hmiss), zero j (mt Or.inr hmiss),
    fun l => Int.cast_nonneg (hn l)⟩, by simpa using facet_sign q (negativeRow q k) k⟩

/-- Exactly the four displayed old edges fail to span a face with s.
Both orders are allowed, and no adjacency or distinctness premise is needed. -/
theorem missing10_iff_marked (q : Bool) (i j : V) :
    missing10 q i.castSucc j.castSucc ↔ (i, j) ∈ markedEdges q ∨ (j, i) ∈ markedEdges q := by
  have ne (l : V) : l.castSucc ≠ (9 : W) := l.castSucc_ne_last
  simp [missing10, exposed10_iff, allowed10, ne, (ne i).symm, (ne j).symm]
  refine ⟨fun ⟨hne, ha, ht⟩ => of_not_not fun h =>
    ht ((triangle_iff_values q i j hne).mpr (zero_at_s q i j (path_cover q i j ha)
      (positive_path q i j) (negative_facet q i j h))), ?_⟩
  intro hm
  obtain ⟨hne, ha, hi, hj⟩ := endpoints q i j hm
  refine ⟨hne, ha, fun ht => ?_⟩
  obtain ⟨f, hf, he, hs⟩ := (triangle_iff_values q i j hne).mp ht
  exact forced q i j hm f hf
    (fun l => if e : l = i then e ▸ he.1.ge else
      if e' : l = j then e' ▸ he.2.1.ge else (he.2.2 l e e').le)
    he.1 he.2.1 (he.2.2 3 hi hj) hs

/-- A missing triangle is detected by visibility. Every old facet containing
both endpoints has its defining function strictly positive at s. -/
theorem missing10_iff_hidden (q : Bool) (i j : V) :
    missing10 q i.castSucc j.castSucc ↔
      ∀ r k, i ∉ facetSupport q r k → j ∉ facetSupport q r k →
        0 < valueAtS (fun v => (facetWeight q r k v : ℝ)) := by
  rw [missing10_iff_marked, marked_iff_hits]
  refine ⟨fun h r k hi hj => ?_, fun h k => or_iff_not_imp_left.mpr fun hi => ?_⟩
  · have ne : r ≠ negativeRow q k := fun e => (h k).elim (e ▸ hi) (e ▸ hj)
    simpa [ne] using facet_sign q r k
  · exact of_not_not fun hj =>
      (h _ k hi hj).not_gt (by simpa using facet_sign q (negativeRow q k) k)

open scoped Classical in
theorem marked_edges_exact (q : Bool) :
    (Finset.univ.filter fun p : V × V =>
      p.1 < p.2 ∧ missing10 q p.1.castSucc p.2.castSucc) = markedEdges q := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, missing10_iff_marked]
  exact ⟨fun ⟨h, hm⟩ => hm.resolve_right fun he => h.not_gt (marked_edges_ordered q j i he).1,
    fun h => ⟨(marked_edges_ordered q i j h).1, Or.inl h⟩⟩

open scoped Classical in
theorem four_marks (q : Bool) :
    (Finset.univ.filter fun p : V × V =>
      p.1 < p.2 ∧ missing10 q p.1.castSucc p.2.castSucc).card = 4 := by
  rw [marked_edges_exact]
  decide +revert

open scoped Classical in
theorem maximum_mark_degree (q : Bool) :
    IsGreatest (Set.range fun i : V =>
      (Finset.univ.filter fun j : V => missing10 q i.castSucc j.castSucc).card)
      (if q then 3 else 2) := by
  simp_rw [missing10_iff_marked]
  refine ⟨⟨1, ?_⟩, Set.forall_mem_range.mpr ?_⟩
  all_goals decide +revert

/-- Figure 2 as a statement about Euclidean segments and triangles.
For either orientation of an old pair, all three sides through the pair and
the new vertex are edges but the triangle is not a face exactly for the marked pairs. -/
theorem euclidean_mark_iff (q : Bool) (i j : V) :
    let x := euclid ∘ p10 q
    let H := euclideanHull (p10 q)
    (i ≠ j ∧
      IsExposed ℝ H (segment ℝ (x 9) (x i.castSucc)) ∧
      IsExposed ℝ H (segment ℝ (x 9) (x j.castSucc)) ∧
      IsExposed ℝ H (segment ℝ (x i.castSucc) (x j.castSucc)) ∧
      ¬ IsExposed ℝ H (convexHull ℝ (x '' {9, i.castSucc, j.castSucc}))) ↔
      (i, j) ∈ markedEdges q ∨ (j, i) ∈ markedEdges q := by
  rw [← missing10_iff_marked]
  have ne (l : V) : l.castSucc ≠ (9 : W) := l.castSucc_ne_last
  have edge (u v : W) : IsExposed ℝ (euclideanHull (p10 q))
      (segment ℝ (euclid (p10 q u)) (euclid (p10 q v))) ↔ allowed10 u v :=
    (euclidean_edge_iff (p10 q) u v).trans
      ((segment_exposed_iff (p10_injective q) (vertices_ten q) u v).trans (exposed10_iff q u v))
  simp only [euclidean_subhull_iff]
  simp (config := {contextual := true}) [edge, missing10, exposed10_iff, allowed10,
    triangle10, (ne i).symm, (ne j).symm, triple_exposed_iff (p10_injective q) (vertices_ten q)]

end PolytopeReconstruction
