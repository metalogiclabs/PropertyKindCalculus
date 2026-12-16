import PropertyKindCalculus.Requirements.RotationAnnotations
import Lean
open Lean PropertyKindCalculus PropertyKindCalculus.Requirements

run_cmd do
  let env ← getEnv
  for ref in refsForRequirement env "R20" do
    unless (env.find? ref.decl).isSome do throwError "missing {ref.decl}"
    IO.println s!"TAG {ref.note} {ref.role.label} {ref.decl}"
  for m in [`PropertyKindCalculus.RotationMatrix, `PropertyKindCalculus.FrameQuaternion,
      `PropertyKindCalculus.QuaternionReal] do
    let i := env.header.moduleNames.idxOf m
    let some data := env.header.moduleData[i]? | throwError "missing module {m}"
    for ci in data.constants do
      let name := ci.name
      let axioms ← collectAxioms name
      for a in axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} in {name}"
      if ci.isTheorem && !name.isInternal && !isPrivateName name then
        IO.println s!"PROOF {name} {axioms}"
