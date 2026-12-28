import Std

/- Finite theorem from the sealed anonymous table. Bits index the 28 pairs
   (i,j) in lexicographic order, 0 <= i < j < 8. Each question costs one.
   The CSPICE-to-table interface is qualified separately, not axiomatized. -/
namespace Receiver
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Q := Fin 64
def table : List Nat := [0, 254082, 105415791, 254082, 220081850, 0, 0, 8065, 0, 254082, 215583823, 177399970, 220081850, 0, 0, 8065, 0, 0, 215583823, 0, 126666264, 0, 0, 8065, 0, 0, 105415791, 177276960, 126666264, 0, 0, 8065, 0, 254082, 105415791, 126822042, 220081850, 0, 0, 8065, 0, 254082, 215583823, 220081850, 220081850, 0, 0, 8065, 0, 0, 215583823, 220057144, 126666264, 0, 0, 8065, 0, 0, 105415791, 126666264, 126666264, 0, 0, 8065]
def raw : Nat := 266338303
def physical : Nat := 266199039
def column (q : Q) : Nat := table[q.val]?.getD 0
def basis : List Nat := [0,254082,105415791,220081850,8065,215583823,177399970,126666264,177276960,126822042,220057144]
def split : List Q → Nat
  | [] => 0
  | q :: qs => column q ||| split qs
def Covers (t : Nat) (s : List Q) : Prop := (split s &&& t) = t
def Exact (t : Nat) (s : List Q) : Prop := split s = t

private theorem listed (q : Q) : column q ∈ basis := by
  have allCols : ∀ x : Fin 64, column x ∈ basis := by decide +kernel
  exact allCols q

-- All suites of length at most three, padded by the empty cut.
private theorem certificate :
    basis.all (fun a => basis.all (fun b => basis.all (fun c =>
      ((a ||| (b ||| (c ||| 0))) &&& physical) != physical))) = true := by
  decide +kernel

private theorem fails (a b c : Nat) (ha : a ∈ basis) (hb : b ∈ basis)
    (hc : c ∈ basis) : ((a ||| (b ||| (c ||| 0))) &&& physical) ≠ physical := by
  have h := List.all_eq_true.mp certificate a ha
  have i := List.all_eq_true.mp h b hb
  simpa using List.all_eq_true.mp i c hc

theorem lower (s : List Q) (h : Covers physical s) : 4 ≤ s.length := by
  have z : 0 ∈ basis := by decide
  match s with
  | [] => exact False.elim (fails 0 0 0 z z z h)
  | [a] => exact False.elim (fails _ 0 0 (listed a) z z h)
  | [a,b] => exact False.elim (fails _ _ 0 (listed a) (listed b) z h)
  | [a,b,c] => exact False.elim (fails _ _ _ (listed a) (listed b) (listed c) h)
  | _ :: _ :: _ :: _ :: _ => simp

theorem inclusion (s : List Q) (h : Covers raw s) : Covers physical s := by
  have sub : raw &&& physical = physical := by decide
  unfold Covers at *
  calc
    split s &&& physical = split s &&& (raw &&& physical) := congrArg (fun x => split s &&& x) sub.symm
    _ = (split s &&& raw) &&& physical := (Nat.and_assoc ..).symm
    _ = physical := by rw [h, sub]

theorem exact_covers {t : Nat} {s : List Q} (h : Exact t s) : Covers t s := by
  unfold Covers
  rw [show split s = t from h, Nat.and_self]

def Minimum (p : List Q → Prop) (s : List Q) : Prop :=
  p s ∧ ∀ u, p u → s.length ≤ u.length

theorem required (s : List Q) :
    (Exact raw s → 4 ≤ s.length) ∧ (Exact physical s → 4 ≤ s.length) ∧
    (Covers raw s → 4 ≤ s.length) ∧ (Covers physical s → 4 ≤ s.length) :=
  ⟨fun h => lower s (inclusion s (exact_covers h)), fun h => lower s (exact_covers h),
    fun h => lower s (inclusion s h), lower s⟩

theorem incompatible (a b : Nat) (diff : a ≠ b) (s : List Q) :
    ¬ (Exact a s ∧ Exact b s) :=
  fun h => diff (Eq.trans (Eq.symm h.1) h.2)

theorem no_common_exact (s : List Q) : ¬ (Exact raw s ∧ Exact physical s) :=
  incompatible raw physical (by decide) s

def left : List Q := [2,7,11,51]
def right : List Q := [2,7,10,51]

theorem one_change : Minimum (Exact raw) left ∧ Minimum (Exact physical) right ∧
    left.set 2 10 = right := by
  refine ⟨⟨?_, fun u h => (required u).1 h⟩, ⟨?_, fun u h => (required u).2.1 h⟩, ?_⟩
  · unfold Exact left
    decide +kernel
  · unfold Exact right
    decide +kernel
  · rfl

theorem common_minimum : Minimum (Covers raw) left ∧ Minimum (Covers physical) left := by
  have h := exact_covers one_change.1.1
  exact ⟨⟨h, fun u hu => (required u).2.2.1 hu⟩, ⟨inclusion _ h, lower⟩⟩

theorem alternative : Minimum (Exact raw) [4,15,10,20] ∧
    Minimum (Exact physical) [26,15,27,28] := by
  refine ⟨⟨?_, fun u h => (required u).1 h⟩, ⟨?_, fun u h => (required u).2.1 h⟩⟩
  · unfold Exact
    decide +kernel
  · unfold Exact
    decide +kernel

theorem no_fixed_id (q : Q) :
    (∃ s, Minimum (Exact raw) s ∧ q ∉ s) ∧
    (∃ s, Minimum (Exact physical) s ∧ q ∉ s) := by
  have a : ∀ i : Q, i ∈ left → i ∉ ([4,15,10,20] : List Q) := by decide +kernel
  have b : ∀ i : Q, i ∈ right → i ∉ ([26,15,27,28] : List Q) := by decide +kernel
  constructor
  · by_cases h : q ∈ left
    · exact ⟨_, alternative.1, a q h⟩
    · exact ⟨_, one_change.1, h⟩
  · by_cases h : q ∈ right
    · exact ⟨_, alternative.2, b q h⟩
    · exact ⟨_, one_change.2.1, h⟩

#print axioms no_fixed_id
#print axioms lower
#print axioms no_common_exact
#print axioms one_change
#print axioms common_minimum
end Receiver
