module

public import PolytopeReconstruction.LostTriangle
public import PolytopeReconstruction.FaceLattice

/-! The two different correspondences on nine vertices. -/
@[expose] public section

namespace PolytopeReconstruction

open Matrix

/-- Swap aᵢ with b₋ᵢ and reverse the indices of the m's. -/
def reverseLabels : Equiv.Perm V where
  toFun := ![3,5,4,0,2,1,6,8,7]
  invFun := ![3,5,4,0,2,1,6,8,7]
  left_inv := by decide
  right_inv := by decide

noncomputable def reflect (x : Vec) : Vec := ![-x 0,-x 2,-x 1,x 3 - x 4 / 2,-x 4]

theorem reflect_involutive : Function.Involutive reflect := by
  intro x
  ext i
  fin_cases i <;> simp [reflect, neg_div]

noncomputable def reflection : Vec ≃L[ℝ] Vec :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := reflect
      invFun := reflect
      left_inv := reflect_involutive
      right_inv := reflect_involutive
      map_add' := fun x y => funext fun i => by fin_cases i <;> simp [reflect] <;> ring
      map_smul' := fun a x => funext fun i => by
        fin_cases i <;> simp [reflect]
        ring }

theorem reflect_points (i : V) : reflection (p false i) = p true (reverseLabels i) := by
  ext k
  change reflect (p false i) k = _
  fin_cases i <;> fin_cases k <;> norm_num [reflect, reverseLabels, point, p]

theorem reflect_hull : reflection '' convexHull ℝ (Set.range (p false)) =
    convexHull ℝ (Set.range (p true)) := by
  refine (reflection.toLinearMap.image_convexHull _).trans (congrArg (convexHull ℝ) ?_)
  exact (Set.range_comp (f := p false) (g := reflection)).symm.trans
    ((congrArg Set.range (show reflection ∘ p false = p true ∘ reverseLabels from
        funext reflect_points)).trans (reverseLabels.surjective.range_comp _))

/-- The involution in Euclidean coordinates, with the same action on the hulls. -/
theorem nine_linear_equiv :
    ∃ e : E5 ≃L[ℝ] E5, e '' euclideanHull (p false) = euclideanHull (p true) := by
  refine ⟨euclid.symm.trans (reflection.trans euclid), ?_⟩
  simp [← image_hull, ← reflect_hull, Set.image_image]

theorem nine_same_type :
    Nonempty (FacePoset (euclideanHull (p false)) ≃o FacePoset (euclideanHull (p true))) := by
  rw [← image_hull, ← image_hull, ← reflect_hull]
  exact ⟨((euclidean_face_order _).symm.trans (image_face_order reflection _)).trans
    (euclidean_face_order _)⟩

private def incidentSum (q : Bool) (i : V) : ℤ :=
  ∑ j : V, if i ≠ j ∧ allowed i j then
    (point q i - point q j) ⬝ᵥ (point q i - point q j) else 0

private theorem incidentSum_separates :
    ∀ i j : V, incidentSum false i = incidentSum true j → i = j := by
  decide

private theorem incidentSum_cast (q : Bool) (i : V) :
    (incidentSum q i : ℝ) = ∑ j : V, if i ≠ j ∧ allowed i j then
      dist (euclid (p q i)) (euclid (p q j)) ^ 2 else 0 := by
  simp [incidentSum, dist_sq, sq, p, dotProduct]

/-- The sums of squared incident edge lengths distinguish all nine vertices.
The graph isomorphism need not be assumed to preserve radii. -/
theorem edge_lengths_force_identity (σ : Equiv.Perm V)
    (ha : ∀ i j : V, i ≠ j → (allowed i j ↔ allowed (σ i) (σ j)))
    (hd : ∀ i j : V, i ≠ j → allowed i j →
      dist (euclid (p false i)) (euclid (p false j)) =
        dist (euclid (p true (σ i))) (euclid (p true (σ j)))) :
    σ = Equiv.refl V := by
  refine Equiv.ext fun i => (incidentSum_separates i (σ i) ?_).symm
  apply Int.cast_injective (α := ℝ)
  simp only [incidentSum_cast]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp σ _)
  refine (if_ctx_congr ?_ (fun h => congrArg (· ^ 2) (hd i j h.1 h.2).symm) (fun _ => rfl)).symm
  simp only [ne_eq, σ.injective.eq_iff]
  exact and_congr_right fun h => (ha i j h).symm

theorem radii_force_identity (σ : Equiv.Perm V)
    (h : ∀ i, ‖euclid (p false i)‖ = ‖euclid (p true (σ i))‖) : σ = Equiv.refl V :=
  Equiv.ext fun i => radii_injective true
    (((norm_sq _).symm.trans ((congrArg (· ^ 2) (h i)).symm.trans (norm_sq _))).trans (sq_eq i))

/-- Exactly the six labelled a and b vertices are common, even allowing relabelling. -/
theorem common_vertices (i j : V) :
    euclid (p false i) = euclid (p true j) ↔ i = j ∧ i.val < 6 := by
  simp only [euclid.injective.eq_iff, funext_iff, p, Int.cast_inj]
  decide +revert

theorem nine_triangle (q : Bool) :
    IsExposed ℝ (euclideanHull (p q))
      (convexHull ℝ {euclid (p q 0), euclid (p q 1), euclid (p q 2)}) ↔ q = false := by
  have h := euclidean_subhull_iff (p q) {0, 1, 2}
  simp only [Set.image_insert_eq, Set.image_singleton, Function.comp_apply] at h
  cases q <;> simp [h, lost_triangle.1, lost_triangle.2]

end PolytopeReconstruction
