import Basis
namespace Style
-- Focus on a single hypothetical quaternion admitted by both classifications.
-- The four premises are independent at that quaternion.
inductive Premise where
  | distinct | spice | engineering | single
  deriving DecidableEq

structure Reading where
  s : Bool
  e : Bool
  has : Bool → Bool

open Premise
def holds (m : Reading) : Premise → Prop
  | distinct => m.s ≠ m.e
  | spice => m.has m.s
  | engineering => m.has m.e
  | single => ∀ a b, m.has a → m.has b → a = b

def without : Premise → Reading
  | distinct => ⟨true, true, id⟩
  | spice => ⟨false, true, id⟩
  | engineering => ⟨true, false, id⟩
  | single => ⟨true, false, fun _ => true⟩

theorem other (i j : Premise) (ne : j ≠ i) : holds (without i) j := by
  cases i <;> cases j <;> simp_all [holds, without]

theorem minimal (use : Premise → Prop) :
    (∀ m, (∀ i, use i → holds m i) → False) ↔ ∀ i, use i := by
  constructor
  · intro h i
    apply Classical.byContradiction
    intro hno
    exact h (without i) fun j hj => other i j (fun e => hno (e ▸ hj))
  · intro all m h
    exact RuleAudit.disjoint (Q := Unit) (spice := fun _ => True)
      (engineering := fun _ => True) (style := fun _ a => m.has a)
      (s := m.s) (e := m.e) (h distinct (all _))
      (fun _ _ => h spice (all _)) (fun _ _ => h engineering (all _))
      (fun _ => h single (all _)) () trivial trivial
#print axioms minimal
end Style
