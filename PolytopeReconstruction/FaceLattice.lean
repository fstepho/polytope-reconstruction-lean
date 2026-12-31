module

public import PolytopeReconstruction.Faces
public import PolytopeReconstruction.FaceOrder
public import PolytopeReconstruction.Transports

/-! The face lattice includes the empty face and the entire polytope.
Its order is inclusion, with no labelling or metric data attached. -/
@[expose] public section

namespace PolytopeReconstruction

variable {ι : Type} {x : ι → Vec}

abbrev FacePoset (K : Set E5) := {F : Set E5 // IsExposed ℝ K F}

def faceSets (x : ι → Vec) : Set (Set ι) :=
  {s | IsExposed ℝ (convexHull ℝ (Set.range x)) (convexHull ℝ (x '' s))}

theorem empty_face (x : ι → Vec) : ∅ ∈ faceSets x := by
  simpa [faceSets] using
    (isExposed_empty : IsExposed ℝ (convexHull ℝ (Set.range x)) ∅)

noncomputable def index_order (hx : Function.Injective x)
    (hv : (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x) :
    ↥(faceSets x) ≃o {F : Set Vec // IsExposed ℝ (convexHull ℝ (Set.range x)) F} where
  toFun s := ⟨convexHull ℝ (x '' s.val), s.property⟩
  invFun F := ⟨x ⁻¹' F.val, show IsExposed ℝ _ (convexHull ℝ (x '' (x ⁻¹' F.val))) from
    (exposed_eq_hull F.property) ▸ F.property⟩
  left_inv _ := Subtype.ext (Set.ext fun _ => mem_subhull_iff hx hv)
  right_inv F := Subtype.ext (exposed_eq_hull F.property).symm
  map_rel_iff' := fun {_ _} => ⟨fun h _ hi =>
    (mem_subhull_iff hx hv).mp (h ((mem_subhull_iff hx hv).mpr hi)),
    fun h => convexHull_mono (Set.image_mono h)⟩

/-- Sending a set of vertex labels to its convex hull identifies the two orders. -/
noncomputable def face_order (hx : Function.Injective x)
    (hv : (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x) :
    ↥(faceSets x) ≃o FacePoset (euclideanHull x) := by
  rw [← image_hull]
  exact (index_order hx hv).trans (euclidean_face_order _)

end PolytopeReconstruction
