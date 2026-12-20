import PropertyKindCalculus.Tests.Core.TKConversion
import PropertyKindCalculus.Uncertainty.RobustConformance
open PropertyKindCalculus PropertyKindCalculus.Uncertainty.RobustConformance
open PropertyKindCalculus.Tests.TKConversion

namespace Audit

-- Every conversion admitted by the repaired rules acts like the specified
-- matrix on every vector. Direction is tracked by the FrameChange indices.
theorem action {R Q A : Type} [Zero R] [Add R] [Mul R] {f g : Frame}
    (decode : Q → FrameChange 3 R f g) (product : A → A → A → FrameChange 3 R f g)
    (record : Record (FrameChange 3 R f g) Q A)
    (uses : FrameChange 3 R f g → Prop)
    (one : One uses)
    (links : Binds decode product (repair [record]) record uses)
    (m : FrameChange 3 R f g) (chosen : uses m) (v : Fin 3 → R) :
    m.mulVec v = (denotes decode product record).mulVec v := by
  have hit : form record ∈ repair [record] := by simp [repair]
  rw [((binding_iff decode product one hit).mp links m).mp chosen]

def K : KindOfProperty := {id := "direction cosine", scale := .ratio}
abbrev Model := Nat × Nat × Nat

-- 0, 1, 2, 3 quarter turns about Y. Read Z of +X in thousandths.
def z (t : Nat) : Int := if t = 1 then -1000 else if t = 3 then 1000 else 0

def design (models : List Model) : Design K Model Form Model where
  predict h t := { estimate := ⟨⟨z (match t with
    | .matrix => h.1
    | .quaternion => h.2.1
    | .angles => h.2.2)⟩⟩, allowance := ⟨0⟩ }
  ref := (1,1,1)
  decision := id
  models := models
  pool := repair sample

def run : IO Unit := do
  let rows ← IO.FS.lines "results/models.csv"
  let mut ms : List Model := []
  for row in rows do
    let some [i,j,k] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad model")
    unless i<4 && j<4 && k<4 do throw (IO.userError "bad rotation")
    ms := (i,j,k) :: ms
  unless ms.length == 64 && ms.eraseDups.length == 64 do throw (IO.userError "missing model")
  let d := design ms
  unless (select d 2 ⟨1000⟩).isNone do throw (IO.userError "two tests claimed sufficient")
  let some (e,ts) := select d 3 ⟨1000⟩ | throw (IO.userError "no solution")
  unless e.magnitude == 499 && ts.length == 3 && (repair sample).all (ts.contains ·)
      && !(feasible d 3 500) do throw (IO.userError "incorrect choice")
  IO.println "#152 on the 64 admitted readers: budget 2 fails, budget 3 selects all three forms, 499 ticks pass and 500 touch"

end Audit
def main := Audit.run
