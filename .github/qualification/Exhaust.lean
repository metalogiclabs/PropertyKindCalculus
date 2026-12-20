import PropertyKindCalculus.Conformance
open PropertyKindCalculus.Conformance

def pack (ts : List Nat) := ts.foldl (fun a i => a + 2^i) 0

def main : IO Unit := do
  let candidates := List.range 4
  let tests := List.range 4
  let mut out := ByteArray.empty
  for m in [:65536] do
    let detects := fun (h t : Nat) => m.testBit (4*h+t)
    match synthesize detects tests candidates with
    | none => out := out.push 255
    | some ts =>
      if !ts.Nodup then throw (IO.userError "duplicate")
      out := out.push (pack ts).toUInt8
  IO.FS.writeBinFile "suites.bin" out
  IO.println s!"Generated {out.size} native Lean suites"
