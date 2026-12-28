import PropertyKindCalculus.FrameQuaternion
open PropertyKindCalculus

-- Inputs are the exact integer numerators over a shared power of two.
-- entries is homogeneous of degree two, so its denominator is squared.
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [w,x,y,z] := (line.trimAscii.toString.splitOn " ").map String.toInt!
      | throw (IO.userError "expected four integers")
    let q : EngineeringQuaternion Int := ⟨w,x,y,z⟩
    let p := q.toSpice
    let m := p.entries
    IO.println ([p.scalar,p.vector1,p.vector2,p.vector3] ++
      [m 0 0,m 0 1,m 0 2,m 1 0,m 1 1,m 1 2,m 2 0,m 2 1,m 2 2])
