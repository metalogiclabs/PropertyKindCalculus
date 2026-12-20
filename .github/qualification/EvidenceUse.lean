import PropertyKindCalculus.Uncertainty
open PropertyKindCalculus PropertyKindCalculus.Uncertainty
open PropertyKindCalculus.Uncertainty.RobustConformance
def lengthKind : KindOfProperty := {id := "length", scale := .ratio}

-- Repeated indications centred at 0, 6 or -12 ticks. All centre arithmetic
-- here is exactly representable and explicitly checked. Round the reported
-- U95 outward by comparing with the small integer ticks in the design.
-- This is a scenario conditional on inclusion, with no joint coverage claim.
def reading (x : Int) (step : Float) : IO (Prediction lengthKind) := do
  let y := x.toFloat
  let some e := typeA (k := lengthKind) [⟨y-step⟩, ⟨y⟩, ⟨y+step⟩]
    | throw (IO.userError "invalid type A")
  let some u := e.expanded95 | throw (IO.userError "no expansion")
  unless e.estimate.magnitude == y && u.magnitude > 0 do throw (IO.userError "bad estimate")
  let some n := (List.range 10).find? (fun i => u.magnitude ≤ i.toFloat)
    | throw (IO.userError "out of range")
  IO.println s!"estimate {y}, u {e.stdUnc.magnitude}, U95 {u.magnitude}, outward ticks {n}"
  return {estimate := ⟨⟨x⟩⟩, allowance := ⟨n⟩}

def demo (step : Float) : IO Unit := do
  let a ← reading 0 step
  let b ← reading 6 step
  let c ← reading (-12) step
  let d : Design lengthKind Nat Nat Nat := {
    predict := fun h t => if h = 0 then a else if t = 0 then b else if t = h then c else a
    decision := id, ref := 0, models := [0,1,2], pool := [0,1,2] }
  let answer := fun n => (select d n ⟨10⟩).map fun (q,s) => (q.magnitude,s)
  IO.println s!"budget 1 {answer 1}, budget 2 {answer 2}"
  unless answer 1 == (if step == 1 then none else some (0,[0])) &&
      answer 2 == some ((if step == 1 then 2 else 3),[1,2]) do throw (IO.userError "unexpected")
def main : IO Unit := do
  demo 0.5
  demo 1.0
