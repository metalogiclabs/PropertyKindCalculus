import Std
namespace RuleAudit

/-- The three style clauses imply the fourth if the style names differ. -/
theorem disjoint {Q S : Type} {spice engineering : Q → Prop}
    {style : Q → S → Prop} {s e : S} (distinct : s ≠ e)
    (sp : ∀ q, spice q → style q s) (en : ∀ q, engineering q → style q e)
    (single : ∀ q a b, style q a → style q b → a = b) :
    ∀ q, spice q → ¬ engineering q :=
  fun q a b => distinct (single q s e (sp q a) (en q b))

abbrev Rule := Fin 48

/-- The three style rules have zero-based indices 14–16, disjointness is 17.
A model falsifying just i forces any sufficient restoration to include i
if i is absent. This covers every combination of omissions, including none. -/
def Restores {M : Type} (holds : M → Rule → Prop) (kept add : Rule → Prop) :=
  ∀ m, (∀ j, kept j ∨ add j → holds m j) → ∀ j, holds m j

def missing (kept : Rule → Prop) (i : Rule) := ¬kept i ∧ i ≠ 17

theorem least {M : Type} (holds : M → Rule → Prop)
    (style : ∀ m, holds m 14 → holds m 15 → holds m 16 → holds m 17)
    (witness : ∀ i : Rule, i ≠ 17 → ∃ m, ∀ j, holds m j ↔ j ≠ i)
    (kept : Rule → Prop) :
    Restores holds kept (missing kept) ∧
    ∀ add, Restores holds kept add → ∀ i, missing kept i → add i := by
  classical
  constructor
  · intro m ok i
    have get : ∀ k : Rule, k ≠ 17 → holds m k := by
      intro k ne
      by_cases h : kept k
      · exact ok k (.inl h)
      · exact ok k (.inr ⟨h, ne⟩)
    by_cases h : i = 17
    · subst i
      exact style m (get 14 (by decide)) (get 15 (by decide)) (get 16 (by decide))
    · exact get i h
  · intro add restores i mi
    obtain ⟨m, row⟩ := witness i mi.2
    apply Classical.byContradiction
    intro absent
    have all := restores m (fun j h => (row j).mpr (by
      intro eq
      subst j
      exact h.elim mi.1 absent))
    exact (row i).mp (all i) rfl
end RuleAudit
