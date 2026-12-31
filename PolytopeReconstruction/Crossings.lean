module

public import PolytopeReconstruction.FaceLattice

/-! The three quadrilateral faces in Figure 1. Indices in Fin 3 wrap around. -/
@[expose] public section

namespace PolytopeReconstruction

open Matrix

def a : Fin 3 → V := ![0,1,2]
def b : Fin 3 → V := ![3,4,5]
def m : Fin 3 → V := ![6,7,8]

def quad (i : Fin 3) : Set V := {m i, a i, m (i+1), b (i+1)}

theorem fixed_six (i : Fin 3) :
    p false (a i) = p true (a i) ∧ p false (b i) = p true (b i) := by
  constructor <;> ext k <;> fin_cases i <;> simp [p, point, a, b]

theorem crossings (i : Fin 3) :
    (2 : ℝ) • p false (m i) + (10 : ℝ) • p false (a i) =
      p false (m (i+1)) + (11 : ℝ) • p false (b (i+1)) ∧
    p true (m i) + (11 : ℝ) • p true (a i) =
      (2 : ℝ) • p true (m (i+1)) + (10 : ℝ) • p true (b (i+1)) := by
  constructor <;> ext k
  all_goals fin_cases i <;> fin_cases k <;> norm_num [m, a, b, p, point, Fin.reduceFinMk]

theorem diagonal_changes (i : Fin 3) :
    dist (euclid (p false (m i))) (euclid (p false (a i))) ^ 2 =
      dist (euclid (p true (m i))) (euclid (p true (a i))) ^ 2 + 84 ∧
    dist (euclid (p true (m i))) (euclid (p true (b i))) ^ 2 =
      dist (euclid (p false (m i))) (euclid (p false (b i))) ^ 2 + 84 := by
  fin_cases i <;> norm_num [dist_sq, sq, dotProduct, Fin.sum_univ_succ, p, point, m, a, b]

private noncomputable def normal (q : Bool) : Fin 3 → Vec :=
  if q then ![![196,-356,-214,-22,-199], ![-54,49,-88,103,-1], ![-358,-213,196,-395,212]]
  else ![![88,-49,54,-101,-1], ![214,356,-196,420,-199], ![-196,213,358,-29,212]]

theorem quadrilateral_face (q : Bool) (i : Fin 3) :
    IsExposed ℝ (euclideanHull (p q)) (convexHull ℝ ((euclid ∘ p q) '' quad i)) := by
  refine (euclidean_subhull_iff _ _).mpr (exposed_of_maxima (m i) ⟨normal q i, ?_⟩)
  cases q <;> fin_cases i <;>
    norm_num [quad, m, a, b, Fin.reduceFinMk, Fin.forall_fin_succ, normal,
      dotProduct, Fin.sum_univ_succ, p, point]

end PolytopeReconstruction
