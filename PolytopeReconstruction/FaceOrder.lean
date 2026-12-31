module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! Any isomorphism of two families of vertex sets containing the empty set
and all singletons is induced by a permutation of the vertices. -/

@[expose] public section

namespace PolytopeReconstruction

variable {ι : Type*} {A B : Set (Set ι)}

private theorem singleton_image (e : A ≃o B) (h0 : ∅ ∈ A)
    (ha : ∀ i, {i} ∈ A) (hb : ∀ i, {i} ∈ B) (i : ι) :
    ∃ j, (e ⟨{i}, ha i⟩).val = {j} := by
  have lt : (e ⟨∅, h0⟩).val ⊂ (e ⟨{i}, ha i⟩).val :=
    e.lt_iff_lt.mpr (Set.empty_ssubset.mpr (Set.singleton_nonempty i))
  obtain ⟨j, hj⟩ := Set.nonempty_of_ssubset lt
  have sub : (⟨{j}, hb j⟩ : ↥B) ≤ e ⟨{i}, ha i⟩ := Set.singleton_subset_iff.mpr hj.1
  refine ⟨j, congrArg Subtype.val (sub.eq_or_lt.resolve_right fun h => ?_).symm⟩
  have he : e.symm ⟨{j}, hb j⟩ = ⟨∅, h0⟩ :=
    Subtype.ext (Set.eq_empty_of_ssubset_singleton (e.symm_apply_lt.mpr h))
  exact hj.2 (by rw [← he, e.apply_symm_apply]; exact Set.mem_singleton j)

theorem induced_permutation [Fintype ι] (e : A ≃o B) (h0 : ∅ ∈ A)
    (ha : ∀ i, {i} ∈ A) (hb : ∀ i, {i} ∈ B) :
    ∃ σ : Equiv.Perm ι, ∀ s : Set ι, s ∈ A ↔ σ '' s ∈ B := by
  let f i := (singleton_image e h0 ha hb i).choose
  have hf (i) : (e ⟨{i}, ha i⟩).val = {f i} := (singleton_image e h0 ha hb i).choose_spec
  have inj : Function.Injective f := fun i j h =>
    Set.singleton_injective (congrArg Subtype.val (e.injective
      (Subtype.ext ((hf i).trans ((congrArg singleton h).trans (hf j).symm)))))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have mem (s : ↥A) (i : ι) : σ i ∈ (e s).val ↔ i ∈ s.val :=
    (Set.singleton_subset_iff.symm.trans ((congrArg (· ⊆ (e s).val) (hf i).symm).to_iff.trans
      (e.le_iff_le.trans Set.singleton_subset_iff)))
  have im (s : ↥A) : (e s).val = σ '' s.val :=
    Set.ext (σ.surjective.forall.mpr fun i =>
      (mem s i).trans (by simp))
  refine ⟨σ, fun s => ⟨fun h => im ⟨s, h⟩ ▸ (e ⟨s, h⟩).property, fun h => ?_⟩⟩
  have he : σ '' (e.symm ⟨σ '' s, h⟩).val = σ '' s :=
    (im _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  exact σ.injective.image_injective he ▸ (e.symm ⟨σ '' s, h⟩).property

end PolytopeReconstruction
