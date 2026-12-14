import PropertyKindCalculus.DimensionExamples.OrbitFrames
open PropertyKindCalculus
open PropertyKindCalculus.DimensionExamples.OrbitFrames

namespace ProjectionChecks
noncomputable section
def point := inOrbitPlane polar 0 1
#check_failure (InFrame.toFrameScalar (g := reference polar) (point.component 2))
#check_failure (show InFrame.Coefficient (reference polar) (2 : Fin 3) position ℝ from
  point.component 2)
#check_failure (show InFrame.Coefficient (perifocal polar) (1 : Fin 3) position ℝ from
  point.component 2)

def output := (InFrame.toFrameVector (reference polar) point).component 2
example : output.components ≠ (point.component 2).components := by
  rw [output, InFrame.component_components, InFrame.component_components]
  exact height_moves

def exportPoint (c : Configuration) := exportRows c [inOrbitPlane c.elements 0 1]
example (c : Configuration) :
    FrameRecord.read kernelOf c ⟨.perifocal⟩ .vector position (exportPoint c) =
      some [inOrbitPlane c.elements 0 1] := read_own c _

#check_failure (fun (c : Configuration) =>
  FrameRecord.write kernelOf c (f := ⟨.perifocal⟩) (var := .scalar) (k := position)
    [(inOrbitPlane c.elements 0 1).component 2])
#print axioms FrameLaws.component_recovery_iff
#print axioms InFrame.component_components
#print axioms opposite_readings
#print axioms readInReference_eq_iff
#print axioms readInReference_exportRows
#print axioms read_tagged_iff
end
end ProjectionChecks
