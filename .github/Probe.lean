import PropertyKindCalculus.FrameQuaternion
open PropertyKindCalculus

def coords (q : SpiceQuaternion Int) : List Int := [q.scalar,q.vector1,q.vector2,q.vector3]
def eng (q : SpiceQuaternion Int) : EngineeringQuaternion Int :=
  ⟨q.scalar, -q.vector1, -q.vector2, -q.vector3⟩
def flat (f : Fin 3 → Fin 3 → Int) : List Int :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map (f i)
def main : IO Unit := do
  let mut qs : Array (SpiceQuaternion Int) := #[]
  for a in [-1,0,1] do
    for b in [-1,0,1] do
      for c in [-1,0,1] do
        for d in [-1,0,1] do
          let q : SpiceQuaternion Int := ⟨a,b,c,d⟩
          if q.normSq != 0 then qs := qs.push q
  for q in [SpiceQuaternion.mk (2:Int) (-3) 5 7, ⟨101,2,1,0⟩, ⟨1,9999,0,0⟩, ⟨0,11,13,17⟩] do
    qs := qs.push q
    qs := qs.push (-q)
  for p in qs do
    for q in qs do
      IO.println (coords p ++ coords q ++ coords (p.mul q) ++
        coords (((eng p).mul (eng q)).toSpice) ++ flat p.entries ++
        flat (p.mul q).entries ++ flat (RotationMatrix.product p.entries q.entries) ++
        flat p.conj.entries)
