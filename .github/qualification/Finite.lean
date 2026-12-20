import PropertyKindCalculus.Tests.Core.TKConversion
open PropertyKindCalculus.Tests.TKConversion (One singleton)
namespace FiniteAudit

-- Independent hand transcription of the 48 clauses in the supplied finite
-- interpretation. Quantifiers over graphs of total functions are simplified
-- by substitution. These definitions do not import the Python compiler.
abbrev M := Fin 4
abbrev R := Fin 4
abbrev Q := Fin 8
abbrev H := Bool × Q
abbrev F := Fin 3
def project (q : Q) : M := ⟨q.val % 4, by omega⟩
def neg (q : Q) : Q := q + 4
def exactly {α : Type} (xs : List α) (p : α → Bool) (n : Nat) :=
  (xs.filter p).length = n
def only {α : Type} [DecidableEq α] (xs : List α) (a : α) := (xs.filter (· == a)).length
def ms := List.finRange 4
def qs := List.finRange 8
def vs := List.finRange 3
def angles := List.finRange 4
def ctr (r : R) := r == 1
def vector (r : R) := r == 1
def right (r : R) := r == 1
def rad := 0
def unitOf (_ : Fin 4) := rad
def axisOf (i : F) : F := if i == 1 then 0 else 2

-- In this C4 interpretation every matrix is one of four proper rotations.
-- Orthogonality and handedness are also checked on actual matrices by the oracle.
def proper (m : M) := ms.contains m
def rotation : List Bool := [
  only vs 1 == 1, -- one coordinate rotation about Y
  only angles 3 == 1,
  !(vector 3),
  ms.all (fun r => !(ctr r) || right r),
  angles.all (fun a => only (List.range 7) (unitOf a) == 1),
  unitOf 3 == rad,
  ms.all proper,
  ms.all (fun m => (if proper m then 1 else 0) == 1),
  ms.all (fun m => ms.any (· == m)),
  ms.all (fun m => proper (-m)),
  ms.all (fun a => ms.all fun b => proper (a+b)),
  ms.all (fun r => ms.all fun s => only ms (r+s) == 1),
  ms.all (fun m => ms.any (· == m)),
  vs.all (fun i => only vs (axisOf i) == 1)]

-- Unit quaternions in both styles. Style tags index corresponding
-- representations. The represented rotation and its matrix both have index q mod 4.
def hs : List H := [true,false].flatMap fun s => qs.map (s,·)
def unit (q : H) := hs.contains q
def styled (q : H) (b : Bool) := q.1 == b
def productLaw := qs.all fun a => qs.all fun b => project (a+b) == project a + project b
def quaternion : List Bool := [
  qs.all (fun q => styled (true,q) true),
  qs.all (fun q => styled (false,q) false),
  hs.all (fun q => ([true,false].filter (styled q)).length <= 1),
  qs.all (fun q => !(styled (true,q) false)),
  hs.all (fun q => only hs q == 1), -- scalar part occurrence
  hs.all (fun q => only hs q == 1), -- vector part occurrence
  hs.all unit,
  qs.all (fun q => !(proper (project q)) || unit (true,q)),
  qs.all (fun q => !(unit (true,q)) || only ms (project q) == 1),
  hs.all (fun q => project (neg q.2) == project q.2),
  qs.all (fun q => only qs q == 1),
  qs.all (fun q => ms.all fun m => project (false,q).2 != m || project (true,q).2 == m),
  productLaw,
  hs.all (fun q => only hs (q.1,-q.2) == 1),
  ms.all (fun r => (qs.filter fun q => project q == r).length == 2),
  qs.all (fun q => !(ms.contains (project q)) || unit (true,q)),
  qs.all (fun q => !(unit (true,q)) || only ms (project q) == 1),
  qs.all (fun q => ms.all fun r => project q != r || project q == r),
  productLaw]

-- Three TK frames, ICRF and J2000. All TK frames use J2000 as relative.
-- Frame 0 states M1, frame 1 states S1, frame 2 states three Euler occurrences.
def frames := List.finRange 5
def mat (f : F) : List M := if f == 0 then [1] else []
def quat (f : F) : List Q := if f == 1 then [1] else []
def eul (f : F) : List F := if f == 2 then vs else []
def before : List Bool := [
  frames.all (fun f => only frames f == 1),
  frames.all (fun f => only frames f == 1),
  frames.all (fun f => only ([1,4] : List Nat) (if f.val < 3 then 4 else 1) == 1),
  frames.all (fun f => only frames f == 1),
  frames.all (fun f => !(f.val >= 3 && f.val < 3)),
  vs.all (fun _ => only ([4] : List Nat) 4 == 1),
  vs.all (fun f => only vs f == 1)]
def after : List Bool := [
  vs.all (fun f => (mat f).length == 1 || (quat f).length == 1 || !(eul f).isEmpty),
  vs.all (fun f => (mat f).isEmpty || (quat f).isEmpty),
  vs.all (fun f => (mat f).isEmpty || (eul f).isEmpty),
  vs.all (fun f => (quat f).isEmpty || (eul f).isEmpty),
  vs.all (fun f => (eul f).isEmpty || (eul f).length == 3),
  vs.all (fun f => (quat f).all fun q => unit (true,q)),
  [(3,0)].contains (3,0)] -- ICRF realizes ICRS
def all48 (c : F → M → Prop) : Prop :=
  rotation.all id ∧ quaternion.all id ∧ before.all id ∧ (∀ f, One (c f)) ∧ after.all id

theorem tally : rotation.length = 14 ∧ quaternion.length = 19 ∧
    before.length + 1 + after.length = 15 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem free (c : F → M → Prop) : all48 c ↔ ∀ f, One (c f) := by
  constructor
  · exact fun h => h.2.2.2.1
  · exact fun h => ⟨by decide +kernel, by decide +kernel, by decide +kernel, h, by decide +kernel⟩

theorem countermodels (choice : F → M) : all48 (fun i m => m = choice i) :=
  (free _).mpr fun i => singleton (choice i)

-- Every proper subset of the three obligations still admits an inverse.
theorem omitted (active : F → Prop) (k : F) (absent : ¬active k) :
    ∃ c, all48 c ∧ (∀ i, active i → c i 1) ∧ c k 3 ∧ ¬c k 1 := by
  refine ⟨_, countermodels (fun i => if i = k then 3 else 1), ?_, ?_, ?_⟩
  · intro i hi
    have ne : i ≠ k := by intro e; exact absent (e ▸ hi)
    simp [ne]
  · simp
  · simp

theorem unique (c : F → M → Prop) (valid : all48 c) (linked : ∀ i, c i 1) :
    ∀ i m, c i m ↔ m = 1 := by
  intro i m
  obtain ⟨a, _, one⟩ := (free _).mp valid i
  exact ⟨fun h => (one m h).trans (one 1 (linked i)).symm, fun e => e.symm ▸ linked i⟩
#print axioms free
#print axioms omitted
#print axioms unique
end FiniteAudit
