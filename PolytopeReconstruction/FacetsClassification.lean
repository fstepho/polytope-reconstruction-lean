module

public import PolytopeReconstruction.Facets

/-!
# Classification of the facets

In each crossing, the presence of a positive term on one side forces a
positive term on the other. The sum of the three crossings gives an
additional condition depending on which polytope we use. These conditions
alone force every nonempty support to contain one of the twelve listed sets.
-/

@[expose] public section

namespace PolytopeReconstruction
open Matrix

private abbrev Propagates (q : Bool) (x : V → Bool) : Prop :=
  (∀ i : Fin 3, (x (m i) ∨ x (a i)) ↔ (x (m (i+1)) ∨ x (b (i+1)))) ∧
  ∃ i : Fin 3, x (if q then a i else b i) = true

private abbrev Contains (q : Bool) (x : V → Bool) : Prop :=
  ∃ (i : Fin 3) (k : Fin 4), ∀ v, v ∈ facetSupport q i k → x v = true

private theorem patterns : ∀ q x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : Bool,
    let x := ![x₀,x₁,x₂,y₀,y₁,y₂,z₀,z₁,z₂]
    Propagates q x → Contains q x := by
  decide +kernel

private theorem propagation_cover (q : Bool) (x : V → Bool) : Propagates q x → Contains q x := by
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] = x := by
    funext j
    fin_cases j <;> rfl
  exact hx ▸ patterns q (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)

/-- Adding the three equations forces a positive b in P and a positive a in Q. -/
private theorem endpoint {q : Bool} {f : V → ℝ} (hf : CrossingValues q f)
    (hn : ∀ v, 0 ≤ f v) (hp : ∃ v, 0 < f v) :
    ∃ i : Fin 3, 0 < f (if q then a i else b i) := by
  cases q <;> simp [CrossingValues, Fin.forall_fin_succ, Fin.exists_fin_succ, a, b, m] at *
  all_goals grind only

/-- Every nonempty support contains a path through at most two m's
or a triple of m's together with the exceptional endpoint. -/
theorem contains_facet_support {q : Bool} {f : V → ℝ} (hf : CrossingValues q f)
    (hn : ∀ v, 0 ≤ f v) (hp : ∃ v, 0 < f v) :
    ∃ (i : Fin 3) (k : Fin 4), ∀ v, v ∈ facetSupport q i k → 0 < f v := by
  let x : V → Bool := fun v => decide (0 < f v)
  suffices hx : Propagates q x by simpa [Contains, x] using propagation_cover q x hx
  refine ⟨fun i => ?_, by simpa [x] using endpoint hf hn hp⟩
  specialize hf i
  cases q <;> simp [x] at hf ⊢
  all_goals grind only

/-- The order on exposed faces is the reverse inclusion order of their supports. -/
theorem face_support_iff (q : Bool) (S : Set V) :
    S ∈ faceSets (p q) ↔
      ∃ f : V → ℝ, CrossingValues q f ∧ (∀ v, 0 ≤ f v) ∧ ∀ v, 0 < f v ↔ v ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact iff_of_true (empty_face _) ⟨fun _ => 1,
      (crossing_values_iff q _).mpr ⟨1, 0, by simp⟩, fun _ => zero_le_one, by simp⟩
  refine (hull_exposed_iff (p_injective q) (vertices_nine q) hi).trans ⟨?_, ?_⟩
  · rintro ⟨c, he, hl⟩
    exact ⟨fun v => c ⬝ᵥ p q i - c ⬝ᵥ p q v,
      (crossing_values_iff q _).mpr ⟨_, c, fun _ => rfl⟩,
      fun v => sub_nonneg.mpr
        ((Classical.em (v ∈ S)).elim (fun h => (he v h).ge) (fun h => (hl v h).le)),
      fun v => ⟨fun h hv => h.ne' (sub_eq_zero.mpr (he v hv)), fun hv => sub_pos.mpr (hl v hv)⟩⟩
  rintro ⟨f, hf, hn, hs⟩
  obtain ⟨d, c, hc⟩ := (crossing_values_iff q f).mp hf
  have eq (v : V) (hv : v ∈ S) : d = c ⬝ᵥ p q v :=
    sub_eq_zero.mp ((hc v).symm.trans ((le_of_not_gt fun h => (hs v).mp h hv).antisymm (hn v)))
  exact ⟨c, fun j hj => (eq i hi).symm.trans (eq j hj),
    fun j hj => (sub_pos.mp (((hs j).mpr hj).trans_eq (hc j))).trans_eq (eq i hi)⟩

private theorem support_nonempty : ∀ (q : Bool) (i : Fin 3) (k : Fin 4),
    ∃ v, v ∈ facetSupport q i k := by
  decide +kernel

private theorem proper_face (q : Bool) (i : Fin 3) (k : Fin 4) :
    (facetSupport q i k)ᶜ ∈ faceSets (p q) ∧ (facetSupport q i k)ᶜ ≠ Set.univ := by
  obtain ⟨hc, hn, hs⟩ := facet_weight_spec q i k
  refine ⟨(face_support_iff _ _).mpr ⟨_, hc, fun v => Int.cast_nonneg (hn v), ?_⟩,
    (Set.ne_univ_iff_exists_notMem _).mpr ?_⟩
  · simpa only [Int.cast_pos, Set.notMem_compl_iff] using hs
  · simpa only [Set.notMem_compl_iff] using support_nonempty q i k

private theorem cover_proper_face {q : Bool} {S : Set V} (hf : S ∈ faceSets (p q))
    (hne : S ≠ Set.univ) : ∃ (i : Fin 3) (k : Fin 4), S ⊆ (facetSupport q i k)ᶜ := by
  obtain ⟨f, hc, hn, hs⟩ := (face_support_iff _ _).mp hf
  obtain ⟨i, k, hk⟩ := contains_facet_support hc hn
    (((Set.ne_univ_iff_exists_notMem _).mp hne).imp fun v => (hs v).mpr)
  exact ⟨i, k, fun v hv h => (hs v).mp (hk v h) hv⟩

/-- Maximal proper exposed faces in the order of label sets. By `face_order`,
this order is isomorphic to that of all faces of the Euclidean convex hull. -/
def FacetLabels (q : Bool) (S : Set V) : Prop :=
  S ∈ faceSets (p q) ∧ S ≠ Set.univ ∧
    ∀ T ∈ faceSets (p q), T ≠ Set.univ → S ⊆ T → S = T

/-- All facets of the two nine-vertex polytopes. The first three columns
have identical vertex labels in both polytopes. The last column changes
the exceptional endpoint. -/
theorem facet_labels_iff (q : Bool) (S : Set V) :
    FacetLabels q S ↔ ∃ (i : Fin 3) (k : Fin 4), S = (facetSupport q i k)ᶜ := by
  constructor
  · rintro ⟨hf, hne, hmax⟩
    obtain ⟨i, k, hk⟩ := cover_proper_face hf hne
    exact ⟨i, k, hmax _ (proper_face q i k).1 (proper_face q i k).2 hk⟩
  rintro ⟨i, k, rfl⟩
  refine ⟨(proper_face q i k).1, (proper_face q i k).2, fun T hf hne hs => ?_⟩
  obtain ⟨j, l, hl⟩ := cover_proper_face hf hne
  obtain ⟨rfl, rfl⟩ := facet_antichain q j i l k
    (fun _ hv => (Set.compl_subset_compl.mp (hs.trans hl)) hv)
  exact hs.antisymm hl

private theorem same_support : ∀ (i j : Fin 3) (k l : Fin 4),
    (∀ v, v ∈ facetSupport false i k ↔ v ∈ facetSupport true j l) ↔
      i = j ∧ k = l ∧ k < 3 := by
  decide +kernel

/-- Under the common labelling, precisely the nine short paths yield common facets. -/
theorem common_facets_iff (S : Set V) :
    FacetLabels false S ∧ FacetLabels true S ↔
      ∃ (i k : Fin 3), S = (facetSupport false i k.castSucc)ᶜ := by
  rw [facet_labels_iff, facet_labels_iff]
  constructor
  · rintro ⟨⟨i, k, rfl⟩, j, l, hs⟩
    have hk := ((same_support i j k l).mp (Set.ext_iff.mp (compl_injective hs))).2.2
    exact ⟨i, ⟨k.val, hk⟩, rfl⟩
  rintro ⟨i, k, rfl⟩
  exact ⟨⟨i, k.castSucc, rfl⟩, i, k.castSucc, compl_inj_iff.mpr (Set.ext
    ((same_support i i k.castSucc k.castSucc).mpr ⟨rfl, rfl, k.isLt⟩))⟩

private theorem count_indices {n : ℕ} (q : Bool) (κ : Fin n → Fin 4)
    (hk : Function.Injective κ) (P : Set V → Prop)
    (hs : ∀ S, P S ↔ ∃ (i : Fin 3) (k : Fin n), S = (facetSupport q i (κ k))ᶜ) :
    Nat.card {S // P S} = 3 * n := by
  let f : Fin 3 × Fin n → {S // P S} := fun p =>
    ⟨_, (hs _).mpr ⟨p.1, p.2, rfl⟩⟩
  suffices h : Function.Bijective f by
    simpa [Nat.card_prod] using (Nat.card_congr (Equiv.ofBijective f h)).symm
  refine ⟨fun p r h => ?_, fun S => ?_⟩
  · have he : facetSupport q p.1 (κ p.2) = facetSupport q r.1 (κ r.2) :=
      compl_injective (congrArg Subtype.val h)
    have hpr := facet_antichain q p.1 r.1 (κ p.2) (κ r.2) (fun _ hv => he ▸ hv)
    exact Prod.ext hpr.1 (hk hpr.2)
  · obtain ⟨i, k, he⟩ := (hs _).mp S.property
    exact ⟨(i, k), Subtype.ext he.symm⟩

theorem facet_count (q : Bool) : Nat.card {S // FacetLabels q S} = 12 :=
  count_indices q id Function.injective_id (FacetLabels q) (facet_labels_iff q)

theorem common_facet_count :
    Nat.card {S // FacetLabels false S ∧ FacetLabels true S} = 9 :=
  count_indices false Fin.castSucc (Fin.castSucc_injective 3) _ common_facets_iff

/-- The b-triangle is exchanged for the a-triangle. In Q use the sum
of the three exceptional witnesses, rescaled to give value 11 at each m. -/
theorem nine_b_triangle (q : Bool) :
    IsExposed ℝ (euclideanHull (p q))
      (convexHull ℝ {euclid (p q 3), euclid (p q 4), euclid (p q 5)}) ↔ q = true := by
  have h : IsExposed ℝ (euclideanHull (p q)) (convexHull ℝ ((euclid ∘ p q) '' {3,4,5})) ↔
      {3,4,5} ∈ faceSets (p q) := euclidean_subhull_iff _ _
  simp only [Set.image_insert_eq, Set.image_singleton, Function.comp_apply] at h
  rw [h, face_support_iff]
  constructor
  · rintro ⟨f, hf, hn, hs⟩
    obtain ⟨i, hi⟩ := endpoint hf hn ⟨0, (hs 0).mpr (by decide)⟩
    exact (show ∀ (r : Bool) (j : Fin 3),
      (if r then a j else b j) ∉ ({3,4,5} : Set V) → r = true by decide) q i ((hs _).mp hi)
  rintro rfl
  refine ⟨![1,1,1,0,0,0,11,11,11], ?_⟩
  norm_num [CrossingValues, Fin.forall_fin_succ, a, b, m]

/- Pass from sets of labels to actual Euclidean subsets. -/

private noncomputable abbrev subHull (q : Bool) (S : Set V) : Set E5 :=
  convexHull ℝ ((euclid ∘ p q) '' S)

private theorem subHull_image (q : Bool) (S : Set V) :
    subHull q S = euclid '' convexHull ℝ (p q '' S) := by
  rw [subHull, Set.image_comp]
  exact (euclid.toLinearMap.image_convexHull _).symm

private theorem subHull_subset (q : Bool) {S T : Set V} :
    subHull q S ⊆ subHull q T ↔ S ⊆ T := by
  rw [subHull_image, subHull_image, Set.image_subset_image_iff euclid.injective]
  exact ⟨fun h _ hS => (mem_subhull_iff (p_injective q) (vertices_nine q)).mp
    (h ((mem_subhull_iff (p_injective q) (vertices_nine q)).mpr hS)),
    fun h => convexHull_mono (Set.image_mono h)⟩

private theorem subHull_injective (q : Bool) : Function.Injective (subHull q) :=
  fun _ _ h => ((subHull_subset q).mp h.le).antisymm ((subHull_subset q).mp h.ge)

private theorem subHull_proper (q : Bool) {S : Set V} :
    subHull q S ≠ euclideanHull (p q) ↔ S ≠ Set.univ := by
  have he : subHull q Set.univ = euclideanHull (p q) := by
    rw [subHull_image, Set.image_univ, image_hull]
  rw [← he, ne_eq, (subHull_injective q).eq_iff]

private theorem subHull_of_exposed {q : Bool} {F : Set E5}
    (h : IsExposed ℝ (euclideanHull (p q)) F) : ∃ S, F = subHull q S := by
  have ht := Set.image_preimage_eq F euclid.surjective
  have h' : IsExposed ℝ (convexHull ℝ (Set.range (p q))) (euclid ⁻¹' F) := by
    simpa only [← image_exposed_iff euclid, ht, image_hull] using h
  exact ⟨_, ht.symm.trans ((congrArg (Set.image euclid) (exposed_eq_hull h')).trans
    (subHull_image q _).symm)⟩

/-- A facet is an inclusion-maximal proper exposed face. -/
def FacetOf (K F : Set E5) : Prop :=
  IsExposed ℝ K F ∧ F ≠ K ∧ ∀ G, IsExposed ℝ K G → G ≠ K → F ⊆ G → F = G

/-- All twelve facets as Euclidean convex hulls, with equality of subsets
and maximality among arbitrary geometric faces. -/
theorem euclidean_facet_iff (q : Bool) (F : Set E5) :
    FacetOf (euclideanHull (p q)) F ↔
      ∃ (i : Fin 3) (k : Fin 4),
        F = convexHull ℝ ((euclid ∘ p q) '' (facetSupport q i k)ᶜ) := by
  constructor
  · rintro ⟨hf, hn, hm⟩
    obtain ⟨S, rfl⟩ := subHull_of_exposed hf
    obtain ⟨i, k, hk⟩ := cover_proper_face ((euclidean_subhull_iff _ _).mp hf)
      ((subHull_proper q).mp hn)
    exact ⟨i, k, hm _ ((euclidean_subhull_iff _ _).mpr (proper_face q i k).1)
      ((subHull_proper q).mpr (proper_face q i k).2) ((subHull_subset q).mpr hk)⟩
  rintro ⟨i, k, rfl⟩
  obtain ⟨hf, hn, hm⟩ := (facet_labels_iff q _).mpr ⟨i, k, rfl⟩
  refine ⟨(euclidean_subhull_iff _ _).mpr hf, (subHull_proper q).mpr hn,
    fun G hG hne hsub => ?_⟩
  obtain ⟨T, rfl⟩ := subHull_of_exposed hG
  exact congrArg (subHull q) (hm T ((euclidean_subhull_iff _ _).mp hG)
    ((subHull_proper q).mp hne) ((subHull_subset q).mp hsub))

theorem euclidean_facet_count (q : Bool) :
    Nat.card {F // FacetOf (euclideanHull (p q)) F} = 12 := by
  let f : {S // FacetLabels q S} → {F // FacetOf (euclideanHull (p q)) F} := fun S =>
    ⟨subHull q S.val, (euclidean_facet_iff q _).mpr
      (((facet_labels_iff q _).mp S.property).imp fun _ h =>
        h.imp fun _ he => congrArg (subHull q) he)⟩
  suffices h : Function.Bijective f from
    (Nat.card_congr (Equiv.ofBijective f h)).symm.trans (facet_count q)
  refine ⟨fun _ _ h => Subtype.ext (subHull_injective q (congrArg Subtype.val h)), fun F => ?_⟩
  obtain ⟨i, k, hk⟩ := (euclidean_facet_iff q _).mp F.property
  exact ⟨⟨_, (facet_labels_iff q _).mpr ⟨i, k, rfl⟩⟩, Subtype.ext hk.symm⟩

end PolytopeReconstruction
