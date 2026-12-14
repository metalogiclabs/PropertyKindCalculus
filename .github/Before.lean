module

import PropertyKindCalculus.DimensionExamples.OrbitFrames
import all PropertyKindCalculus.Frame

open PropertyKindCalculus
open PropertyKindCalculus.DimensionExamples.OrbitFrames

namespace ComponentTransport

/-- The two routes have the same type. The number retained by scalar transport
differs from the third coordinate measured along the reference axis. -/
theorem scalar_transport_ne_reference_height :
    let x := inOrbitPlane polar 0 1
    InFrame.toFrameScalar (g := reference polar) (x.component 2) ≠
      (InFrame.toFrameVector (reference polar) x).component 2 := by
  intro x h
  apply height_moves
  have he := congrArg InFrame.components h
  rw [InFrame.toFrameScalar_components, InFrame.component_components,
    InFrame.component_components] at he
  exact he.symm

/-- The reference height is the second orbital coordinate in this polar orbit. -/
theorem reference_height (y : ℝ) :
    let e := polarConfiguration.elements
    ((InFrame.toFrameVector (reference e) (inOrbitPlane e 0 y)).component 2).components = y := by
  intro e
  rw [InFrame.component_components, InFrame.toFrameVector_components]
  change (toReference polarConfiguration.elements).mulVec ![0, y, 0] 2 = y
  rw [configurations_elements.1, toReference_eq, mulVec_eq_sum]
  simp [FrameChange.thirdFirstThird, polar, FrameChange.aboutThird, FrameChange.aboutFirst,
    quarter, PropertyKindCalculus.DimensionExamples.OrbitFrames.none, FrameChange.comp,
    Fin.sum_univ_succ]

/-- Write just the scalar obtained by extracting orbital height and carrying
the resulting number to the reference frame. Both operations use the public API. -/
noncomputable def scalarRecord (y : ℝ) : FrameRecord Configuration OrbitFrame ℝ :=
  let c := polarConfiguration
  let x := inOrbitPlane c.elements 0 y
  FrameRecord.write kernelOf c (f := ⟨.reference⟩) [InFrame.toFrameScalar (x.component 2)]

/-- Reading the scalar record under the same configuration succeeds for every y. -/
theorem scalar_accepted (y : ℝ) :
    (FrameRecord.read kernelOf polarConfiguration ⟨.reference⟩ .scalar position
      (scalarRecord y)).isSome :=
  (FrameRecord.read_isSome_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩

theorem identical_records : scalarRecord 1 = scalarRecord (-1) := rfl

/-- Even if the reader knows the source axis and convention, the records
do not determine the coordinate along the reference axis. -/
theorem no_height_recovery :
    ¬ ∃ recover : FrameRecord Configuration OrbitFrame ℝ → ℝ, ∀ y : ℝ,
      recover (scalarRecord y) =
        ((InFrame.toFrameVector (reference polarConfiguration.elements)
          (inOrbitPlane polarConfiguration.elements 0 y)).component 2).components := by
  rintro ⟨recover, h⟩
  have hp : recover (scalarRecord 1) = 1 := (h 1).trans (reference_height 1)
  have hm : recover (scalarRecord (-1)) = -1 := (h (-1)).trans (reference_height (-1))
  have bad : (1 : ℝ) = -1 := hp.symm.trans ((congrArg recover identical_records).trans hm)
  norm_num at bad

#print axioms scalar_transport_ne_reference_height
#print axioms reference_height
#print axioms scalar_accepted
#print axioms identical_records
#print axioms no_height_recovery

end ComponentTransport
