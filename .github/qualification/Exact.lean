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

-- The indices in the certificate are lexicographic. Reconstruct the permutations independently.
def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun i => (perms n (xs.erase i)).map (i :: ·)

abbrev M := V × V × V
def cols (i j : Nat) : M :=
  let f := fun v => actual (base.set! i j) (back v)
  (f (1,0,0), f (0,1,0), f (0,0,1))

def applyM (m : M) (v : V) : V :=
  let ((a,b,c),(d,e,f),(g,h,i)) := m
  let (x,y,z) := v
  (a*x+d*y+g*z, b*x+e*y+h*z, c*x+f*y+i*z)

def columns := ((List.range 60).map fun n => cols (n/10) (n%10)).toArray
def fast (q : List Nat) (n : Nat) : Int :=
  let y := q.foldr (fun i v => applyM columns[10*i+n/10^i%10]! v) (actual base input)
  y.2.2

def certify : IO Unit := do
  let data ← IO.FS.readBinFile "rivals.bin"
  let ps := (perms 6 slots).toArray
  unless data.size == 2000000 && ps.size == 720 && ps[0]! == slots do
    throw (IO.userError "bad input")
  let best := 1744 * 5^72
  let mut winners := #[]
  let mut ties := 0
  for i in [0:1000000] do
    let j := data[2*i]!.toNat + 256 * data[2*i+1]!.toNat
    unless 0 < j && j < 720 do throw (IO.userError s!"bad rival at {i}")
    let ref := fast slots i
    let gap := (ref-fast ps[j]! i).natAbs
    unless gap ≤ best do throw (IO.userError s!"bound failed at {i}")
    if gap == best then
      ties := ties+1
      if (ps.extract 1 ps.size).all (fun p => (ref-score p i).natAbs ≥ best) then
        winners := winners.push i
  unless winners == #[205394] do throw (IO.userError s!"unexpected winners {winners}")
  IO.println s!"Lean exact upper bounds 1000000, equality candidates {ties}, winners {winners}"
