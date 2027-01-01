import Reference
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [``Reference.typed]
  repeat
    let n :: rest := pending | break
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``PropertyKindCalculus.LevelKind.about_ref_free then
      throwError "Unexpected use of the PKC conclusion"
    unless n.toString.startsWith "Reference." do continue
    let some ci := env.find? n | throwError "Missing {n}"
    for dep in ci.getUsedConstantsAsSet do
      pending := dep :: pending
  for target in [``BehaviouralCongruence.greatest_invariant, ``BehaviouralCongruence.behEq_obsCompatible,
      ``PropertyKindCalculus.LevelKind.mem_about, ``PropertyKindCalculus.LevelKind.about] do
    unless seen.contains target do throwError "Missing dependency {target}"
    logInfo m!"Verified dependency {target}"
