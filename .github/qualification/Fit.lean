import PropertyKindCalculus.Uncertainty.RobustConformance
import Exact
open PropertyKindCalculus PropertyKindCalculus.Uncertainty.RobustConformance

def direction : KindOfProperty := { id := "direction cosine", scale := .ratio }

-- One common tick is 1/(2*5^78), so even the touching endpoint is exact.
def solve (values : Array (Int × Int)) (pool : List Nat) : IO Unit := do
  let problem : Design direction Nat Nat Nat := {
    predict := fun h t =>
      let v := values[h]!
      { estimate := ⟨⟨2 * (if t = 1 then v.1 else v.2)⟩⟩, allowance := ⟨0⟩ }
    decision := id
    models := List.range 720
    ref := 0
    pool := pool }
  let some (e, ts) := select problem 1 ⟨2*5^78⟩ | throw (IO.userError "unexpected refusal")
  let expected := if pool == [1] then 1 else 205394
  let gap := if expected = 1 then 41973581*5^61 else 1744*5^72
  unless e.magnitude + 1 == gap && ts == [expected] &&
      !feasible problem 1 gap && feasible problem 1 (gap - 1) do
    throw (IO.userError s!"incorrect optimum {ts} at {e.magnitude}")
  IO.println s!"pool {pool}, selected {ts}, last feasible {e.magnitude}, first overlap {gap}"

def main : IO Unit := do
  let mut vals := #[]
  let h ← IO.FS.Handle.mk "independent.csv" .write
  for q in orders slots do
    let a := score q 1
    let b := score q 205394
    h.putStrLn s!"{String.join (q.map toString)},{a},{b}"
    vals := vals.push (a,b)
  unless vals.size == 720 && (orders slots).head? == some slots do
    throw (IO.userError "wrong catalogue")
  solve vals [1]
  solve vals [205394]
  solve vals [1,205394]
