import PropertyKindCalculus.Conformance
open PropertyKindCalculus.Conformance
abbrev V := Int × Int × Int
def axes := #[3,1,3,2,1,2]
def cs : Array (Int × Int) := #[(3,4),(4,-3),(-3,4),(-4,-3),(0,5),(5,0),(4,3),(-3,-4),(-5,0),(0,-5)]
def base := #[0,1,2,3,6,7]
def slots := List.range 6

-- Each coordinate action has denominator 5. The product's denominator is 5^6.
def act (i j : Nat) (back : Bool) (v : V) : V :=
  let (x,y,z) := v
  let (c,s) := cs[j]!
  let s := if back then -s else s
  match axes[i]! with
  | 1 => (5*x,c*y+s*z,c*z-s*y)
  | 2 => (c*x-s*z,5*y,s*x+c*z)
  | _ => (c*x+s*y,c*y-s*x,5*z)

def actual (x : Array Nat) (v : V) : V := slots.foldr (fun i => act i x[i]! false) v
def back (v : V) : V := slots.foldl (fun w i => act i base[i]! true w) v
def input : V := (1,0,0)

-- Read Z of X after applying only single-setting observations and inverse baseline.
-- Common denominator 5^(6+6*12) = 5^78. Slot 0 is the least significant digit.
def score (q : List Nat) (n : Nat) : Int :=
  let y := q.foldr (fun i v =>
    actual (base.set! i (n / 10^i % 10)) (back v)) (actual base input)
  y.2.2

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => (orders is).flatMap fun p =>
    (List.range (p.length+1)).map fun j => p.take j ++ i :: p.drop j

def main : IO Unit := do
  let qs := orders slots
  let pool := List.range 1000000
  let chosen := plan score (fun p => p) slots qs pool
  IO.println s!"Lean plan from {pool.length} settings and {qs.length} orders: {chosen}"
  let some [n] := chosen | throw (IO.userError "expected exactly one scalar")
  let h ← IO.FS.Handle.mk "grid.csv" .write
  for q in qs do
    h.putStrLn s!"{String.join (q.map toString)},{n},{score q 0},{score q n}"
