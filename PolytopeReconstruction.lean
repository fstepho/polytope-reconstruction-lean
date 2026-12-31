module

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import PolytopeReconstruction.Crossings
public import PolytopeReconstruction.ExactMarks
public import PolytopeReconstruction.FacetsClassification
public import PolytopeReconstruction.Isometry
public import PolytopeReconstruction.Midpoints
public import PolytopeReconstruction.PathFaces
public import PolytopeReconstruction.Polytope
public import PolytopeReconstruction.Relabelling
public import PolytopeReconstruction.TenFaces

/-!
# A missing triangle in polytope reconstruction

The two examples for Martin Winter, *Rigidity, Tensegrity, and Reconstruction of
Polytopes Under Metric Constraints*, IMRN 2024, doi:10.1093/imrn/rnad298.
The common data use the same labels throughout. The negative conclusions
allow arbitrary isometries or order isomorphisms.
-/

@[expose] public section

namespace PolytopeReconstruction

attribute [local instance] Convexity.ConvexSpace.ofModule

/-- Each pair of distinct indices spans an exposed segment exactly when adjacent.
Only increasing pairs are counted. The diagonal of the certificate relation is ignored. -/
def SameData {ι : Type} [Fintype ι] [LinearOrder ι]
    (x : Bool → ι → Vec) (adj : ι → ι → Prop) [DecidableRel adj] (edges : ℕ) : Prop :=
  (∀ q : Bool,
    Convexity.IsPolytope ℝ (euclideanHull (x q)) ∧
    (0 : E5) ∈ interior (euclideanHull (x q)) ∧
    affineSpan ℝ (Set.range (euclid ∘ x q)) = ⊤ ∧
    Function.Injective (euclid ∘ x q) ∧
    (euclideanHull (x q)).extremePoints ℝ = Set.range (euclid ∘ x q) ∧
    ∀ i j, i ≠ j →
      (IsExposed ℝ (euclideanHull (x q)) (segment ℝ (euclid (x q i)) (euclid (x q j))) ↔
        adj i j)) ∧
  (Finset.univ.filter fun ij : ι × ι => ij.1 < ij.2 ∧ adj ij.1 ij.2).card = edges ∧
  (∀ i, ‖euclid (x false i)‖ = ‖euclid (x true i)‖) ∧
  (∀ i j, i ≠ j → adj i j →
    dist (euclid (x false i)) (euclid (x false j)) =
      dist (euclid (x true i)) (euclid (x true j)))

private theorem same_data {ι : Type} [Fintype ι] [LinearOrder ι]
    {x : Bool → ι → Vec} {adj : ι → ι → Prop} [DecidableRel adj] {edges : ℕ}
    (hi : ∀ q, Function.Injective (x q))
    (ho : ∀ q, (0 : Vec) ∈ interior (convexHull ℝ (Set.range (x q))))
    (hv : ∀ q, (convexHull ℝ (Set.range (x q))).extremePoints ℝ = Set.range (x q))
    (he : ∀ q i j, (∃ c : Vec, c ⬝ᵥ x q i = c ⬝ᵥ x q j ∧
        ∀ k, k ≠ i → k ≠ j → c ⬝ᵥ x q k < c ⬝ᵥ x q i) ↔ adj i j)
    (hn : (Finset.univ.filter fun ij : ι × ι => ij.1 < ij.2 ∧ adj ij.1 ij.2).card = edges)
    (hr : ∀ i, sq (x false i) = sq (x true i))
    (hd : ∀ i j, adj i j → sq (x false i - x false j) = sq (x true i - x true j)) :
    SameData x adj edges :=
  ⟨fun q => ⟨finite_isPolytope (euclid ∘ x q), euclidean_inside (ho q),
      affineSpan_eq_top_of_nonempty_interior ⟨0, euclidean_inside (ho q)⟩,
      euclid.injective.comp (hi q), euclidean_vertices (hv q),
      fun i j _ => (euclidean_edge_iff (x q) i j).trans
        ((segment_exposed_iff (hi q) (hv q) i j).trans (he q i j))⟩,
    hn, fun i => norm_eq_of_sq_eq (hr i),
    fun i j _ hij => dist_eq_of_sq_sub_eq (hd i j hij)⟩

/-- Theorem 1. Counterexample to Winter's Conjecture 1.1.
The hulls are linearly equivalent but not isometric. The unique length-preserving
graph isomorphism fixes the six common vertices. The first three span a triangle with all three sides
in both edge graphs, but the triangle is a face only for `q = false`. -/
theorem nine_vertex_theorem :
    SameData p allowed 30 ∧
    IsEmpty (euclideanHull (p false) ≃ᵢ euclideanHull (p true)) ∧
    Nonempty (FacePoset (euclideanHull (p false)) ≃o FacePoset (euclideanHull (p true))) ∧
    (∃ e : E5 ≃L[ℝ] E5, e '' euclideanHull (p false) = euclideanHull (p true)) ∧
    (∀ i j : V, euclid (p false i) = euclid (p true j) ↔ i = j ∧ i.val < 6) ∧
    (∀ (q : Bool) (i j : V), i.val < 3 → j.val < 3 → i ≠ j →
      IsExposed ℝ (euclideanHull (p q)) (segment ℝ (euclid (p q i)) (euclid (p q j)))) ∧
    (∀ q : Bool, IsExposed ℝ (euclideanHull (p q))
      (convexHull ℝ {euclid (p q 0), euclid (p q 1), euclid (p q 2)}) ↔ q = false) ∧
    (∀ σ : Equiv.Perm V,
      (∀ i j : V, i ≠ j → (allowed i j ↔ allowed (σ i) (σ j))) →
      (∀ i j : V, i ≠ j → allowed i j →
        dist (euclid (p false i)) (euclid (p false j)) =
          dist (euclid (p true (σ i))) (euclid (p true (σ j)))) →
      σ = Equiv.refl V) :=
  have data : SameData p allowed 30 := same_data p_injective inside vertices_nine
    (fun q => (nine_vertex_counterexample.1 q).2.2.2) (by decide +kernel) sq_eq sq_sub_eq
  have sides : ∀ i j : V, i.val < 3 → j.val < 3 → allowed i j := by decide
  ⟨data, nine_no_isometry vertices_nine, nine_same_type, nine_linear_equiv, common_vertices,
    fun q i j hi hj hij => ((data.1 q).2.2.2.2.2 i j hij).mpr (sides i j hi hj),
    nine_triangle, edge_lengths_force_identity⟩

/-- Theorem 2. Negative answer to Winter's Question 5.7, even with common radii. -/
theorem ten_vertex_theorem :
    SameData p10 allowed10 39 ∧
    IsEmpty (FacePoset (euclideanHull (p10 false)) ≃o FacePoset (euclideanHull (p10 true))) :=
  ⟨same_data p10_injective inside10 vertices_ten exposed10_iff
      (by decide +kernel) sq10_eq sq10_sub_eq,
    ten_no_order_iso⟩

end PolytopeReconstruction
