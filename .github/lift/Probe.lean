import PropertyKindCalculus.FrameQuaternion
open PropertyKindCalculus

def main : IO Unit := do
  for a in [(-1 : Int), 1] do
    let q : EngineeringQuaternion Int := ⟨6*a,2*a,4*a,5*a⟩
    let p := q.toSpice
    let m := p.entries
    IO.println ([p.scalar,p.vector1,p.vector2,p.vector3] ++
      [m 0 0,m 0 1,m 0 2,m 1 0,m 1 1,m 1 2,m 2 0,m 2 1,m 2 2])
