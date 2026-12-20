import PropertyKindCalculus.Uncertainty.RobustConformance
open PropertyKindCalculus PropertyKindCalculus.Uncertainty.RobustConformance

def K : KindOfProperty := { id := "level", scale := .interval }
def exampleCase (i : Nat) : Design K Nat Nat Nat where
  predict h t :=
    let d := (i / 4^(3*h+t))%4
    let x : Int := if h = 0 then 2*(d : Int)+1 else -(2*(d : Int)+1)
    if h = 2 then { estimate := ⟨⟨0⟩⟩, allowance := ⟨1⟩ }
    else { estimate := ⟨⟨x⟩⟩, allowance := ⟨h⟩ }
  decision := id
  ref := 2
  models := [0,1,2]
  pool := [0,1,2]

def main : IO Unit := do
  let out ← IO.FS.Handle.mk "sweep.csv" .write
  for i in [0:4096] do
    for b in [0:4] do
      for c in [1,4] do
        match select (exampleCase i) b ⟨c⟩ with
        | none => out.putStrLn s!"{i},{b},{c},-1"
        | some (e,ts) => out.putStrLn (String.intercalate "," ((i::b::c::e.magnitude::ts).map toString))
