import PropertyKindCalculus.Examples.TapeCodegenLutEndToEnd
import PropertyKindCalculus.Examples.TapeEndToEndChain
import PropertyKindCalculus.Examples.TapeCodegenLut

open PropertyKindCalculus.Paradigm (LutTable)
open PropertyKindCalculus.Paradigm.TapeCSE (cseCompact)
open PropertyKindCalculus.Paradigm.TapeCodegen
open PropertyKindCalculus.Examples.TapeCodegenLut
open PropertyKindCalculus.Examples.TapeEndToEndChain

/- Check the actual recording and the scalar source at each quarter grid point.
The alternative table agrees at the recording point, but differs at the next test. -/
def replacement : LutTable :=
  { demoLut with values := (demoLut.values.set! 7 8.0).set! 8 1.0 }

def replay : Except String (Nat × Nat × Nat × Nat × Nat) := do
  let (t, id) ← lutRecord
  checkWF t
  let (c, remap) := cseCompact t
  checkWF c
  let some out := remap[id]? | throw "missing output remap"
  let ts ← resolveTables (collectTableNames t) #[demoLut]
  let prog ← SL.genSL c ts
  let other ← SL.genSL c #[replacement]
  if c.size >= t.size || out >= c.size then throw "no compaction or invalid output"
  if (SL.genSL c #[]).isOk then throw "missing table accepted"
  if (resolveTables (collectTableNames t) #[demoLut, replacement]).isOk then
    throw "duplicate name accepted"
  let mut changed := 0
  for l in [:2] do
    for k in [:17] do
      let layer := Float.ofNat l
      let u := Float.ofNat k / 4.0
      let env := fun nm : String =>
        if nm == "layer" then layer else if nm == "u" then u else envBias
      let vals ← evalTapeT demoTables env t
      let actual := SL.run env prog
      let alt := SL.run env other
      if actual.size != c.size || vals.size != t.size || alt.size != c.size then
        throw "slot count"
      for i in [:t.size] do
        let some r := remap[i]? | throw "missing remap"
        if r >= c.size || (actual.getD r 0.0).toBits != (vals.getD i 0.0).toBits then
          throw "raw and remapped values differ"
      let v := actual.getD out 0.0
      let w := alt.getD out 0.0
      if v.toBits != (lutModel (α := Float) layer u envBias).toBits then throw "source disagreement"
      if w.toBits != (replacement.refFetch layer u + envBias * envBias).toBits then throw "alternative"
      if v.toBits != w.toBits then changed := changed + 1
      if l == 1 && k == 9 && !(v == 6.5 && w == 6.5) then throw "recording"
      if l == 1 && k == 8 && !(v == 7.25 && w == 8.25) then throw "separating coordinate"
  return (t.size, c.size, id, out, changed)

#print axioms pipeline_cone_iff
#print axioms pipeline_slots_iff
#print axioms pipeline_denotes_tables
#print axioms PropertyKindCalculus.Examples.TapeCodegenLutEndToEnd.lut_pipeline
#check PropertyKindCalculus.Examples.TapeCodegenLutEndToEnd.lut_pipeline
#eval replay
#guard replay.isOk
