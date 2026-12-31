module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-! The three pairs in the proof of Theorem 1, in any real inner product space. -/

@[expose] public section

namespace PolytopeReconstruction

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem perm_opposite (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (σ (i + 1) = σ i + 1 ∧ σ (i - 1) = σ i - 1) ∨
    (σ (i + 1) = σ i - 1 ∧ σ (i - 1) = σ i + 1) := by
  have h : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i - 1 ∧ i + 1 ≠ i - 1 := by decide
  have h' : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (j = i + 1 ∧ k = i - 1) ∨ (j = i - 1 ∧ k = i + 1) := by decide
  exact h' _ _ _ (σ.injective.ne (h i).1) (σ.injective.ne (h i).2.1) (σ.injective.ne (h i).2.2)

private theorem flip_orthogonal (f : E →ᵃⁱ[ℝ] E) {x y u v : E}
    (hu : f u = u) (hv : f v = v) (hx : f x = y) (hy : f y = x) :
    ⟪x - y, u - v⟫ = 0 := by
  have h := f.linearIsometry.inner_map_map (x -ᵥ y) (u -ᵥ v)
  rw [f.map_vsub, f.map_vsub, hx, hy, hu, hv] at h
  rw [← neg_vsub_eq_vsub_rev x y, inner_neg_left] at h
  exact neg_eq_self.mp h

/-- An affine isometry permuting three unordered pairs fixes all six points if
the three opposite side lengths of the midpoint triangle are distinct and
no segment joining a pair is perpendicular to the corresponding opposite side. -/
theorem fixed_pairs_of_scalene_midpoints (f : E →ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin 3))
    (a b c : Fin 3 → E) (hc : ∀ i, c i = midpoint ℝ (a i) (b i))
    (hsc : Function.Injective fun i => dist (c (i + 1)) (c (i - 1)))
    (hproj : ∀ i, ⟪a i - b i, c (i + 1) - c (i - 1)⟫ ≠ 0)
    (hpairs : ∀ i, (f (a i) = a (σ i) ∧ f (b i) = b (σ i)) ∨
      (f (a i) = b (σ i) ∧ f (b i) = a (σ i))) :
    ∀ i, f (a i) = a i ∧ f (b i) = b i := by
  have hc' (i : Fin 3) : f (c i) = c (σ i) := by
    rw [hc i, hc (σ i)]
    have hm : f (midpoint ℝ (a i) (b i)) = midpoint ℝ (f (a i)) (f (b i)) :=
      f.toAffineMap.map_midpoint _ _
    rcases hpairs i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [hm, ha, hb]
    exact midpoint_comm _ _
  have hs (i : Fin 3) : σ i = i := by
    apply hsc
    change dist (c (σ i + 1)) (c (σ i - 1)) = dist (c (i + 1)) (c (i - 1))
    rw [← f.dist_map (c (i + 1)) (c (i - 1)), hc', hc']
    rcases perm_opposite σ i with ⟨hj, hk⟩ | ⟨hj, hk⟩ <;> rw [hj, hk]
    exact dist_comm _ _
  have hfix (i : Fin 3) : f (c i) = c i := (hc' i).trans (congrArg c (hs i))
  intro i
  have h := hpairs i
  rw [hs i] at h
  exact h.resolve_right fun hflip =>
    hproj i (flip_orthogonal f (hfix (i + 1)) (hfix (i - 1)) hflip.1 hflip.2)

end PolytopeReconstruction
