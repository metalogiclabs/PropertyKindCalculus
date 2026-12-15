module
public import PropertyKindCalculus.Frame
import all PropertyKindCalculus.Frame
public import Core

public section

open PropertyKindCalculus
namespace Native
open FrameRecovery

def position : KindOfProperty := { id := "position", scale := .ratio }

def vec {R : Type} (x y z : R) (i : Fin 3) := match i.val with
  | 0 => x | 1 => y | _ => z

/-- False is the orbit frame, true the reference frame. -/
def tilt (sign : Int) : FrameChange 3 Int false true :=
  ⟨vec (vec 1 0 0) (vec 0 0 (-sign)) (vec 0 sign 0)⟩

def kernel (rev : Bool) (_ : Unit) : FrameKernel Bool 3 Int where
  definition
    | false => .fixedOffset true (tilt (if rev then -1 else 1))
    | true => .inertial
  depth := 1

theorem grounded (r : Bool) : (kernel r ()).Grounded := by
  intro f
  cases f <;> trivial

theorem orthonormal (r : Bool) : (kernel r ()).IsOrthonormal := by
  intro f
  cases f
  · change (tilt (if r then -1 else 1)).IsOrthonormal
    unfold FrameChange.IsOrthonormal
    cases r <;> decide
  · trivial

abbrev orbit : (kernel false ()).Frame := ⟨false⟩

def pos (x y : Int) : InFrame orbit .vector position (Fin 3 → Int) := ⟨⟨vec x y 0⟩⟩

def z (x y : Int) := (InFrame.toFrameVector ⟨true⟩ (pos x y)).components 2

theorem polar (x y : Int) : z x y = y := by
  change (0 : Int) * x + (1 * y + (0 * 0 + 0)) = y
  simp

def rows (s : Bool) (a b : Int) :=
  if s then [(pos b a).component 1, (pos b a).component 0]
  else [(pos a b).component 0, (pos a b).component 1]

def record (s : Bool) (a b : Int) : FrameRecord Unit Bool Int :=
  FrameRecord.write (kernel false) () (rows s a b)

theorem accepted (s : Bool) (a b : Int) :
    FrameRecord.read (kernel false) () orbit .coordinate position (record s a b) =
      some (rows s a b) := FrameRecord.read_write _ _ _

theorem identical (a b : Int) : record false a b = record true a b := by rfl

def target (s : Bool) (a b : Int) := if s then z b a else z a b

theorem opposite :
    record false 1 (-1) = record true 1 (-1) ∧
    target false 1 (-1) = -1 ∧ target true 1 (-1) = 1 := by
  exact ⟨identical _ _,polar _ _,polar _ _⟩

theorem tag_iff {T : Type} (tag : Bool → T) :
    (∃ read : T → FrameRecord Unit Bool Int → Int, ∀ s a b,
      read (tag s) (record s a b) = target s a b) ↔ tag false ≠ tag true := by
  have value (s : Bool) (a b : Int) : target s a b = height s a b := by
    cases s <;> simp [target, height, polar]
  rw [← order_iff (0 : Int) 1 (by decide) tag]
  constructor
  · rintro ⟨read,h⟩
    refine ⟨fun t a b => read t (record false a b), ?_⟩
    intro s a b
    have eq := (h s a b).trans (value s a b)
    cases s <;> exact eq
  · rintro ⟨read,h⟩
    refine ⟨fun t r => match r.rows with
      | [a,b] => read t a b
      | _ => 0, ?_⟩
    intro s a b
    rw [value]
    cases s <;> exact h _ _ _

def readHeight (r : Bool) (data : FrameRecord Unit Bool (Fin 3 → Int)) :=
  (FrameRecord.read (kernel r) () ⟨false⟩ .vector position data).map fun xs =>
    xs.map fun p => (InFrame.toFrameVector ⟨true⟩ p).components 2

theorem interpretation :
    let data := FrameRecord.write (kernel false) () [pos 0 1]
    readHeight false data = some [1] ∧ readHeight true data = some [-1] := by
  exact ⟨rfl,rfl⟩

def dropped (y : Int) := FrameRecord.write (kernel false) () [(pos 0 y).component 2]

theorem projection :
    ¬ ∃ read : FrameRecord Unit Bool Int → Int, ∀ y, read (dropped y) = z 0 y := by
  rintro ⟨read,h⟩
  have eq : dropped 1 = dropped (-1) := rfl
  have e := congrArg read eq
  rw [h,h,polar,polar] at e
  contradiction

def change (r : Bool) (v : Fin 3 → Int) :=
  ((kernel r ()).change ⟨false⟩ ⟨true⟩).mulVec v 2

theorem pooled :
    ¬ ∃ read : (Fin 3 → Int) → Int, ∀ x y : Fin 3 → Int,
      read (fun i => x i + y i) = change false x + change true y := by
  rintro ⟨read,h⟩
  let v := vec (0 : Int) 1 0
  let w := fun _ : Fin 3 => (0 : Int)
  have same : (fun i => v i + w i) = fun i => w i + v i := by
    funext i
    exact Int.add_comm _ _
  have bad := congrArg read same
  rw [h,h] at bad
  exact (by decide : (1 : Int) ≠ -1) bad

/-! One coordinate on a circular orbit. Each world interprets Unit using
its own tilt. The tag is extra information outside the common record. -/
namespace Circular
open FrameRecovery.Inclinations
variable {n : Nat} {E : Fin n → Fin n → Prop}

def sinQ (i : Nat) : Rat := (m i : Rat) / ((m i+1 : Nat) : Rat)
def cosQ (i : Nat) : Rat := ((2*i+1 : Nat) : Rat) / ((m i+1 : Nat) : Rat)

theorem den (i : Nat) : ((m i+1 : Nat) : Rat) ≠ 0 :=
  fun e => Nat.succ_ne_zero (m i) (Rat.natCast_inj.mp e)

theorem unit (i : Nat) : cosQ i * cosQ i + sinQ i * sinQ i = 1 := by
  have eq := congrArg (fun a : Nat => (a : Rat)) (unit_circle i)
  simp only [Nat.pow_two, Rat.natCast_add, Rat.natCast_mul] at eq
  have inv := Rat.mul_inv_cancel _ (den i)
  unfold cosQ sinQ
  simp only [Rat.div_def, Rat.natCast_add, Rat.natCast_mul] at inv ⊢
  grind

theorem inj {i j : Nat} (h : sinQ i = sinQ j) : i = j := by
  have a : sinQ i * ((m i+1 : Nat) : Rat) = (m i : Rat) := Rat.div_mul_cancel (den i)
  have b : sinQ j * ((m j+1 : Nat) : Rat) = (m j : Rat) := Rat.div_mul_cancel (den j)
  apply distinct (y := 1) (by decide)
  simp only [Nat.mul_one]
  apply Rat.natCast_inj.mp
  rw [Rat.natCast_mul, Rat.natCast_mul, ← a, ← b, h]
  grind

theorem nz (i : Nat) (p : 0 < m i) : sinQ i ≠ 0 := by
  intro h
  have e : sinQ i * ((m i+1 : Nat) : Rat) = (m i : Rat) := Rat.div_mul_cancel (den i)
  rw [h, Rat.zero_mul] at e
  exact Nat.ne_of_gt p (Rat.natCast_inj.mp e.symm)

def rot (i : Nat) : FrameChange 3 Rat false true :=
  ⟨vec (vec 1 0 0) (vec 0 (cosQ i) (-(sinQ i))) (vec 0 (sinQ i) (cosQ i))⟩

def K (i : Nat) (_ : Unit) : FrameKernel Bool 3 Rat where
  definition
    | false => .fixedOffset true (rot i)
    | true => .inertial
  depth := 1

theorem grounded (i : Nat) : (K i ()).Grounded := by intro f; cases f <;> trivial

theorem orthonormal (i : Nat) : (K i ()).IsOrthonormal := by
  intro f
  cases f
  · change (rot i).IsOrthonormal
    have h := unit i
    simp [FrameChange.IsOrthonormal, Fin.forall_fin_succ, rot, vec]
    grind
  · trivial

abbrev Record := FrameRecord Unit Bool Rat

def atPoint (x : Sample E) :
    InFrame (⟨false⟩ : (K (world x).val ()).Frame) .vector position (Fin 3 → Rat) :=
  let t := slot x.i x.j
  ⟨⟨vec (cosQ t) (sinQ t) 0⟩⟩

def wire (x : Sample E) : Record :=
  FrameRecord.write (K (world x).val) () [(atPoint x).component 1]

theorem accepts (x : Sample E) (i : Nat) :
    (FrameRecord.read (K i) () ⟨false⟩ .coordinate position (wire x)).isSome :=
  (FrameRecord.read_isSome_iff _ _ _ _ _ _).2 ⟨rfl,rfl,rfl,rfl⟩

def referenceZ (x : Sample E) := (InFrame.toFrameVector ⟨true⟩ (atPoint x)).components 2

theorem height (x : Sample E) :
    referenceZ x = sinQ (world x).val * sinQ (slot x.i x.j) := by
  rw [referenceZ, InFrame.toFrameVector_components]
  simp [FrameKernel.change,
    FrameKernel.toInertial, FrameKernel.toInertialWithin, FrameKernel.follow,
    FrameChange.mulVec, FrameChange.comp, FrameChange.transpose, FrameChange.id,
    FrameChange.retag, K, rot, vec, atPoint, InFrame.components, Rat.add_zero, Rat.zero_add]

theorem equal_slots {x y : Sample E} (h : wire x = wire y) : x.i = y.i ∧ x.j = y.j := by
  have e : sinQ (slot x.i x.j) = sinQ (slot y.i y.j) :=
    congrArg (fun r : Record => r.rows.headD 0) h
  exact slot_injective (inj e)

theorem same_world {x y : Sample E} (h : wire x = wire y) (e : referenceZ x = referenceZ y) :
    world x = world y := by
  obtain ⟨a,b⟩ := equal_slots h
  rw [height,height,← a,← b] at e
  have p := congrArg (fun v => v * (sinQ (slot x.i x.j))⁻¹) e
  apply Fin.ext
  apply inj
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel _ (nz _ (positive x)), Rat.mul_one] using p

theorem equal_height {x y : Sample E} (h : wire x = wire y) (e : world x = world y) :
    referenceZ x = referenceZ y := by
  obtain ⟨a,b⟩ := equal_slots h
  rw [height,height,a,b,e]

/-- One rational height query, one coordinate in and one coordinate out.
The relation E specifies exactly which off-diagonal samples are reachable. -/
theorem static_iff_coloring (E : Fin n → Fin n → Prop) {T : Type} (tag : Fin n → T) :
    (∃ read : Record × T → Rat,
      ∀ x : Sample E, read (wire x, tag (world x)) = referenceZ x) ↔
    ∀ i j, E i j → i ≠ j → tag i ≠ tag j := by
  rw [recovery_iff (fun x : Sample E => (wire x, tag (world x))) referenceZ]
  constructor
  · intro h i j edge ne same
    let a : Sample E := ⟨i,j,.inr edge,false⟩
    let b : Sample E := ⟨i,j,.inr edge,true⟩
    exact ne (same_world (x := a) (y := b) rfl (h a b (Prod.ext rfl same)))
  · intro color x y e
    obtain ⟨hw,ht⟩ := Prod.mk.inj e
    apply equal_height hw
    obtain ⟨hi,hj⟩ := equal_slots hw
    have sep : x.i ≠ x.j → tag x.i ≠ tag x.j :=
      fun ne => color _ _ (x.allowed.resolve_left ne) ne
    unfold world at ht ⊢
    rw [← hi, ← hj] at ht ⊢
    by_cases eq : x.i = x.j
    · simp [eq]
    · generalize x.side = s, y.side = t at ht ⊢
      cases s <;> cases t
      · rfl
      · exact False.elim (sep eq ht)
      · exact False.elim (sep eq ht.symm)
      · rfl

theorem complete (n : Nat) {T : Type} (tag : Fin n → T) :
    (∃ read : Record × T → Rat, ∀ x : Sample (fun _ _ : Fin n => True),
      read (wire x, tag (world x)) = referenceZ x) ↔
    ∀ i j, tag i = tag j → i = j := by
  rw [static_iff_coloring]
  constructor
  · intro h i j e
    exact Classical.byContradiction fun ne => h i j trivial ne e
  · exact fun h i j _ ne eq => ne (h i j eq)

/-- Even if all pairs are allowed, one bit computed from the world and
the public record suffices. No private sample index is given to the encoder. -/
theorem adaptive (E : Fin n → Fin n → Prop) :
    ∃ send : Fin n × Record → Bool, ∃ read : Record × Bool → Rat,
      ∀ x : Sample E, read (wire x, send (world x, wire x)) = referenceZ x := by
  let bit := fun x : Sample E => decide (world x = x.j)
  have enc := recovery_iff (fun x : Sample E => (world x,wire x)) bit
  have he : ∀ x y : Sample E, (world x,wire x) = (world y,wire y) → bit x = bit y := by
    intro x y e
    obtain ⟨hw,hp⟩ := Prod.mk.inj e
    unfold bit
    rw [hw, (equal_slots hp).2]
  obtain ⟨send,hs⟩ := enc.mpr he
  have hd : ∀ x y : Sample E, (wire x,bit x) = (wire y,bit y) → referenceZ x = referenceZ y := by
    intro x y e
    obtain ⟨hp,hb⟩ := Prod.mk.inj e
    obtain ⟨hi,hj⟩ := equal_slots hp
    have law (z : Sample E) : world z = if bit z then z.j else z.i := by
      unfold bit world
      cases z.side <;> simp
    apply equal_height hp
    rw [law x, law y, hi, hj, hb]
  obtain ⟨read,hr⟩ := (recovery_iff (fun x : Sample E => (wire x, bit x)) referenceZ).mpr hd
  refine ⟨send,read,fun x => ?_⟩
  rw [hs,hr]

theorem necessary {i j : Fin n} (e : E i j) (ne : i ≠ j) :
    ¬ ∃ read : Record → Rat, ∀ x : Sample E, read (wire x) = referenceZ x := by
  rintro ⟨read,h⟩
  have bad := (static_iff_coloring E (fun _ => ())).mp ⟨fun q => read q.1,h⟩
  exact bad i j e ne rfl

end Circular
end Native
