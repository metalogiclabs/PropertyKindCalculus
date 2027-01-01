import BehaviouralCongruence
import PropertyKindCalculus.Bounds

open BehaviouralCongruence PropertyKindCalculus
namespace Reference

/-- Integer coordinates in a fixed logarithmic scale. Only its reference varies. -/
structure Reading where
  centre : Int
  gain : Int
  test : Int

def shift (d : Int) (x : Reading) : Reading :=
  ⟨x.centre - d, x.gain, x.test - d⟩

def changes : ActionMonoid Int Reading where
  one := 0
  mul := Int.add
  act := shift
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_assoc := Int.add_assoc
  one_act := by intro x; cases x; simp [shift]
  mul_act := by
    intro a b x
    change shift (a + b) x = shift a (shift b x)
    simp only [shift, Reading.mk.injEq]
    exact ⟨by omega, True.intro, by omega⟩

/-- The proposed identification is fixed independently of the verdict. -/
def Same (x y : Reading) : Prop :=
  x.gain = y.gain ∧ x.test - x.centre = y.test - y.centre

theorem stable : Invariant changes Same := by
  intro d x y h
  change Same (shift d x) (shift d y)
  unfold Same at *
  simp only [shift]
  omega

def Safe (v : Reading → Prop) : Prop :=
  ∀ x y, Same x y → BehEq changes v x y

def AllShifts (v : Reading → Prop) : Prop :=
  ∀ d x, v x ↔ v (shift d x)

/-- Maximality gives sufficiency. The identity observation gives necessity. -/
theorem criterion (v : Reading → Prop) : Safe v ↔ AllShifts v := by
  constructor
  · intro h d x
    apply Iff.of_eq
    apply behEq_obsCompatible changes v
    apply h
    simp only [Same, shift]
    exact ⟨True.intro, by omega⟩
  · intro h
    apply greatest_invariant changes v Same stable
    intro x y hxy
    have e : shift (x.centre - y.centre) x = y := by
      cases x; cases y
      simp only [Same, shift, Reading.mk.injEq] at *
      omega
    have p := h (x.centre - y.centre) x
    rw [e] at p
    exact propext p

def verdict (k : LevelKind) (x : Reading) : Prop :=
  (k.about (⟨x.centre⟩ : Quantity k.toKind Int) ⟨x.gain⟩).Mem ⟨x.test⟩

/-- Discharge only the present observation, using PKC's endpoints. -/
theorem now (k : LevelKind) : ObsCompatible (verdict k) Same := by
  intro x y h
  apply propext
  unfold verdict
  rw [LevelKind.mem_about, LevelKind.mem_about]
  change (x.centre + -x.gain ≤ x.test ∧ x.test ≤ x.centre + x.gain) ↔
    (y.centre + -y.gain ≤ y.test ∧ y.test ≤ y.centre + y.gain)
  unfold Same at h
  omega

theorem repaired (k : LevelKind) : Safe (verdict k) :=
  greatest_invariant changes (verdict k) Same stable (now k)

theorem issue164 (k : LevelKind) : AllShifts (verdict k) :=
  (criterion _).mp (repaired k)

/-- The actual typed interface, also allowing different reference labels. -/
theorem typed (k k' : LevelKind) (d : Int)
    (c x : Quantity k.toKind Int) (g : Quantity k.gainKind Int)
    (c' x' : Quantity k'.toKind Int) (g' : Quantity k'.gainKind Int)
    (hc : c'.magnitude = c.magnitude - d) (hg : g'.magnitude = g.magnitude)
    (hx : x'.magnitude = x.magnitude - d) :
    (k.about c g).Mem x ↔ (k'.about c' g').Mem x' := by
  refine (issue164 k d ⟨c.magnitude, g.magnitude, x.magnitude⟩).trans ?_
  unfold verdict
  rw [LevelKind.mem_about, LevelKind.mem_about]
  simp only [shift, hc, hg, hx]

/-- Historical error in the paper's special case: the centre itself is the width.
    This formula is a negative control, not a call to the removed API. -/
def old (x : Reading) : Prop :=
  x.centre - x.centre ≤ x.test ∧ x.test ≤ x.centre + x.centre

theorem zero_only (v : Reading → Prop) (x : Reading) : v x ↔ v (shift 0 x) := by
  have h : shift 0 x = x := changes.one_act x
  rw [h]

theorem old_fails : ¬ Safe old := by
  intro h
  have bad := (criterion old).mp h 30 ⟨30, 30, 50⟩
  revert bad
  unfold old; simp [shift]

/-- Even equality of the two present verdicts misses a future distinction. -/
theorem lost_future : ∃ x y, old x = old y ∧ ¬ BehEq changes old x y := by
  refine ⟨⟨30, 30, 50⟩, ⟨30, 30, 30⟩, propext ?_, ?_⟩
  · simp [old]
  · intro h
    have e := Iff.of_eq (h 30)
    revert e
    unfold old; simp [changes, shift]

#print axioms typed
#print axioms old_fails
#print axioms lost_future
end Reference
