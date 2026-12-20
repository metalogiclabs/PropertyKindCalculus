from pathlib import Path
p=Path('results/Certificate.lean')
p.write_text("""import Paired
import Thin
import Basis
namespace RuleAudit
noncomputable section
def column : Rule → Nat
""" + ''.join(f'  | {i} => Paired.r{i} ||| Thin.r{i}\n' for i in range(48)) +
"""  | ⟨_ + 48, h⟩ => False.elim (by omega)
def expected (j : Rule) : Nat :=
  if j = 17 then 281474976710655 else 281474976710655 - 2^j.val

theorem verified (j : Rule) : column j = expected j := by
  match j with
""" + ''.join(f'  | {i} => change Paired.r{i} ||| Thin.r{i} = expected {i}; rw [Paired.checked{i}, Thin.checked{i}]; rfl\n' for i in range(48)) +
"""
  | ⟨_ + 48, h⟩ => omega
def holds (i j : Rule) := (column j).testBit i.val = true

theorem pattern (i j : Rule) : holds i j ↔ j ≠ i ∨ j = 17 := by
  have test : ∀ x y : Rule, (expected y).testBit x.val = true ↔ y ≠ x ∨ y = 17 := by
    decide +kernel
  unfold holds
  rw [verified]
  exact test i j

theorem certified (kept : Rule → Prop) :
    Restores holds kept (missing kept) ∧
    ∀ add, Restores holds kept add → ∀ i, missing kept i → add i := by
  apply least
  · intro i _ _ _
    exact (pattern i _).mpr (.inr rfl)
  · intro i ne
    refine ⟨i, fun j => ?_⟩
    rw [pattern]
    exact ⟨fun h => h.elim id (fun e f => ne (f.symm.trans e)), Or.inl⟩
#print axioms certified
end
end RuleAudit
""")
