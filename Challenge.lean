module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Polytope.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# A missing triangle in polytope reconstruction

The independent statements of Theorems 1 and 2 use the integer coordinates
of the paper. The two proof slots are for Comparator. The proofs are in
the separate module `PolytopeReconstruction`, which never imports this file.

The Boolean flag selects the side of each example. On each side the same
labels index all measurements. A candidate isometry or order isomorphism
is free to move every vertex. Faces of convex polytopes are exposed,
including the empty face and the entire polytope.
-/

@[expose] public section

namespace PolytopeReconstruction
open Matrix

/-- Labels 0–2 for the a vertices, 3–5 for b and 6–8 for m. -/
abbrev V := Fin 9

/-- The extra label 9 represents s. -/
abbrev W := Fin 10

/-- Real coordinates before equipping the space with a Euclidean norm. -/
abbrev Vec := Fin 5 → ℝ

/-- Real Euclidean five-space. All lengths are measured here. -/
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- Interpret a coordinate tuple as a Euclidean vector. -/
noncomputable def euclid : Vec ≃L[ℝ] E5 := (EuclideanSpace.equiv (Fin 5) ℝ).symm

/-- The convex hull of all labelled points, in Euclidean space. -/
noncomputable def euclideanHull {ι : Type} (x : ι → Vec) : Set E5 :=
  convexHull ℝ (Set.range (euclid ∘ x))

/-- The faces of K ordered by inclusion, without labels or measurements. -/
abbrev FacePoset (K : Set E5) := {F : Set E5 // IsExposed ℝ K F}

/-- The nine integer vectors of P (false) and Q (true), in label order. -/
def point (q : Bool) : V → Fin 5 → ℤ :=
  ![![5,-2,-2,3,8], ![-2,5,-2,-4,-2], ![-2,-2,5,1,-6],
    ![-5,2,2,-1,-8], ![2,-5,2,4,6], ![2,2,-5,-3,2],
    if q then ![9,-10,22,7,0] else ![-9,-22,10,7,0],
    if q then ![22,9,-10,0,14] else ![10,-9,-22,0,14],
    if q then ![-10,22,9,-7,-14] else ![-22,10,-9,-7,-14]]

/-- The points of the first example, with coordinates cast to the reals. -/
noncomputable def p (q : Bool) (i : V) : Vec := fun k => point q i k

/-- The same extra vertex appended to both lists. -/
def point10 (q : Bool) : W → Fin 5 → ℤ :=
  Fin.lastCases ![0,0,0,1,-1] (point q)

/-- Real coordinates of the ten vertices on either side. -/
noncomputable def p10 (q : Bool) (i : W) : Vec := fun k => point10 q i k

/-- Off the diagonal the only non-edges join an m to the a or b of matching index. -/
def allowed (i j : V) : Prop :=
  i.val % 3 ≠ j.val % 3 ∨ (i.val < 6 ↔ j.val < 6)

instance (i j : V) : Decidable (allowed i j) := by unfold allowed; infer_instance

/-- The same adjacency on the old vertices, with all nine edges from s. -/
def allowed10 (i j : W) : Prop :=
  i = 9 ∨ j = 9 ∨ i.val % 3 ≠ j.val % 3 ∨ (i.val < 6 ↔ j.val < 6)

instance (i j : W) : Decidable (allowed10 i j) := by unfold allowed10; infer_instance

attribute [local instance] Convexity.ConvexSpace.ofModule

/-- Both hulls are full-dimensional polytopes with 0 in their interior.
The lists name their vertices exactly once. On distinct labels an edge
is precisely an exposed segment. The count takes each unordered edge once.
Corresponding radii and lengths on all edges agree. -/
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
  by sorry

/-- Theorem 2. Negative answer to Winter's Question 5.7, even with common radii. -/
theorem ten_vertex_theorem :
    SameData p10 allowed10 39 ∧
    IsEmpty (FacePoset (euclideanHull (p10 false)) ≃o FacePoset (euclideanHull (p10 true))) :=
  by sorry

end PolytopeReconstruction
