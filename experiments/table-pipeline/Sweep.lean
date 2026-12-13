import PropertyKindCalculus.Examples.TapeCodegenLut
open PropertyKindCalculus.Examples.TapeCodegenLut

-- The point-mode stub rounds the fetch before adding bias². Three binary32
-- steps below 4 this differs by one ulp from rounding the whole model once.
#guard
  let u := (Float32.ofBits 0x407ffffd).toFloat
  let fetch := (demoLut.refFetch 0.0 u).toFloat32
  let staged := fetch + envBias.toFloat32 * envBias.toFloat32
  let once := (lutModel (α := Float) 0.0 u envBias).toFloat32
  staged.toBits == 0x4103fffe && once.toBits == 0x4103fffd

def main : IO Unit := do
  let mut count := 0
  for n in [:299594] do
    let u := (Float32.ofBits (0x40800000 - n.toUInt32)).toFloat
    let fetch := (demoLut.refFetch 0.0 u).toFloat32
    let staged := fetch + envBias.toFloat32 * envBias.toFloat32
    let once := (lutModel (α := Float) 0.0 u envBias).toFloat32
    let delta := 7.0 * Float.ofNat n / 8388608.0
    let pred := (n % 16 == 3 || n % 16 == 13)
    unless (staged.toBits != once.toBits) == pred &&
        once.toBits == (8.25 - delta).toFloat32.toBits &&
        staged.toBits == ((8.0 - delta).toFloat32 + 0.25).toBits do
      throw (IO.userError s!"unexpected rounding at {n}")
    if pred then count := count + 1
  unless count == 37449 do throw (IO.userError "count")
  IO.println s!"{count} distinct results in 299594 coordinates"
