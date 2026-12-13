import PropertyKindCalculus.Examples.TapeCodegenLut
import PropertyKindCalculus.Torch.Paradigm.TapeCodegen

open PropertyKindCalculus.Paradigm (LutTable)
open PropertyKindCalculus.Paradigm.TapeCSE (cseCompact)
open PropertyKindCalculus.Paradigm.TapeCodegen
open PropertyKindCalculus.Examples.TapeCodegenLut

def samples : List LutTable :=
  let xs := demoLut.values
  [demoLut, { demoLut with values := (xs.set! 7 8.0).set! 8 1.0 }] ++
  ((List.range 10).map fun i => { demoLut with values := xs.set! i (xs[i]! + 1.0) }) ++
  [{ demoLut with values := (xs.set! 1 1.5).set! 2 (-1.0) },
   { demoLut with values := xs.set! 1 (0.5 + 1.0 / 67108864.0) },
   { demoLut with values := xs.set! 1 (0.5 + 1.0 / 16777216.0) }]

def main : IO Unit := do
  let (t, id) ← IO.ofExcept lutRecord
  let (c, r) := cseCompact t
  let some out := r[id]? | throw (IO.userError "missing remap")
  IO.FS.createDirAll "generated"
  let mut bits := ""
  for (tbl, i) in samples.zipIdx do
    for (name, tape, slot) in [("raw", t, id), ("compact", c, out)] do
      let cg ← IO.ofExcept (gen tape [slot] #[tbl] .point)
      unless cg.inputs == #["layer", "u", "bias"] do throw (IO.userError "input order")
      let src := "#include <math.h>\n" ++ lutDataDecl tbl ++ "\n" ++ emitStub "lookup" cg ++
        "const float *samples(void) { return lut_demolut_data; }\n"
      IO.FS.writeFile s!"generated/{name}{i}.c" src
    let prog ← IO.ofExcept (SL.genSL c #[tbl])
    for l in [:2] do
      for k in [:33] do
        let env := fun nm : String =>
          if nm == "layer" then Float.ofNat l else if nm == "u" then Float.ofNat k / 8.0 else envBias
        let some v := (SL.run env prog)[out]? | throw (IO.userError "missing value")
        bits := bits ++ s!"{i},{l},{k},{v.toBits.toNat}\n"
  IO.FS.writeFile "generated/lean.csv" bits
