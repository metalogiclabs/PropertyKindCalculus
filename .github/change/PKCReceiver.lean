import Change
import PropertyKindCalculus.QuaternionReal

namespace PKCReceiver
open Change PropertyKindCalculus
noncomputable section
abbrev Input := {q : EngineeringQuaternion ℝ // q.normSq = 1}
def signed (x : Input) := x.val.toSpice
def matrix (x : Input) := x.val.toMatrix x.property
def action (x : Input) := (matrix x).act
def opp (x : Input) : Input :=
  ⟨-x.val,(x.val.neg_same_matrix x.property).choose⟩

theorem same (x : Input) : matrix (opp x) = matrix x :=
  (x.val.neg_same_matrix x.property).choose_spec

theorem inj {x y : Input} (h : signed x = signed y) : x = y :=
  Subtype.ext (EngineeringQuaternion.toSpice_injective h)

theorem fiber (x y : Input) :
    matrix x = matrix y ↔ y = x ∨ y = opp x := by
  constructor
  · intro h
    have hx : (signed x).Represents (matrix x) := x.val.represents_toMatrix x.property
    have hy : (signed y).Represents (matrix y) := y.val.represents_toMatrix y.property
    rw [← h] at hy
    rcases SpiceQuaternion.same_matrix hx hy with a | b
    · exact Or.inl (inj a)
    · exact Or.inr (inj (show signed y = signed (opp x) from b))
  · rintro (rfl | rfl)
    · rfl
    · exact (same x).symm

theorem action_exact : Exact matrix action :=
  fun _ _ => ⟨fun h => congrArg (fun m : RotationMatrix ℝ => m.act) h,
              fun h => RotationMatrix.act_injective h⟩

theorem matrix_reads_iff {B : Type*} (answer : Input → B) :
    Reads matrix answer ↔ ∀ x, answer x = answer (opp x) := by
  rw [reads_iff]
  constructor
  · exact fun h x => h x _ (same x).symm
  · intro h x y e
    rcases (fiber x y).mp e with rfl | rfl
    · rfl
    · exact h x

def leading (q : EngineeringQuaternion ℝ) : ℝ :=
  if q.scalar = 0 then
    if q.vector1 = 0 then
      if q.vector2 = 0 then q.vector3 else q.vector2
    else q.vector1
  else q.scalar

theorem leading_ne (x : Input) : leading x.val ≠ 0 := by
  rcases x with ⟨⟨a,b,c,d⟩,e⟩
  change a*a+b*b+c*c+d*d = 1 at e
  change (if a = 0 then (if b = 0 then (if c = 0 then d else c) else b) else a) ≠ 0
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · simp only [ite_eq_left ha,ite_eq_left hb,ite_eq_left hc]
        intro hd
        simp [ha,hb,hc,hd] at e
      · simpa only [ite_eq_left ha,ite_eq_left hb,ite_eq_right hc] using hc
    · simpa only [ite_eq_left ha,ite_eq_right hb] using hb
  · simpa only [ite_eq_right ha] using ha

theorem leading_opp (x : Input) : leading (opp x).val = -leading x.val := by
  let q := x.val
  change leading ⟨-q.scalar,-q.vector1,-q.vector2,-q.vector3⟩ = -leading q
  simp only [leading, neg_eq_zero]
  split_ifs <;> rfl

def bit (x : Input) : Bool := decide (0 < leading x.val)

theorem bit_diff (x : Input) : bit x ≠ bit (opp x) := by
  unfold bit
  rw [leading_opp]
  rcases lt_or_gt_of_ne (leading_ne x) with h | h
  · simp [not_lt.mpr h.le, neg_pos.mpr h]
  · simp [h, not_lt.mpr (neg_nonpos.mpr h.le)]

theorem from_action {D : Type*} {r : Input → D} (h : Exact r action)
    {B : Type*} (b : Input → B) : Reads r b ↔ ∀ x, b x = b (opp x) := by
  rw [← matrix_reads_iff, reads_iff, reads_iff]
  exact ⟨fun hr x y e => hr x y ((h x y).mpr ((action_exact x y).mp e)),
         fun hm x y e => hm x y ((action_exact x y).mpr ((h x y).mp e))⟩

theorem signed_diff (x : Input) : signed x ≠ signed (opp x) :=
  fun h => bit_diff x (congrArg bit (inj h))

def half : Input := ⟨⟨0,1,0,0⟩,by simp [EngineeringQuaternion.normSq]⟩

theorem forced : ¬ Reads matrix signed :=
  fun h => signed_diff half ((matrix_reads_iff signed).mp h half)

theorem reverse_reuse : Reads signed action ∧ ¬ Exact signed action := by
  constructor
  · exact (reads_iff signed action).mpr fun _ _ e => congrArg action (inj e)
  · intro h
    exact signed_diff half ((h _ _).mpr ((action_exact _ _).mp (same half).symm))

theorem supplement {T : Type*} (tag : Input → T) :
    Reads (fun x => (matrix x,tag x)) signed ↔
      ∀ x, tag x ≠ tag (opp x) := by
  rw [repair_iff]
  constructor
  · exact fun h x => h x _ (same x).symm (signed_diff x)
  · intro h x y e ne
    rcases (fiber x y).mp e with rfl | rfl
    · exact False.elim (ne rfl)
    · exact h x

theorem one_bit_exact : Exact (fun x => (matrix x,bit x)) signed := by
  intro x y
  exact ⟨(reads_iff (fun z => (matrix z,bit z)) signed).mp ((supplement bit).mpr bit_diff) x y,
    fun e => congrArg (fun z => (matrix z,bit z)) (inj e)⟩

theorem scalar_only_fails {T : Type*} (f : ℝ → T) :
    ¬ Reads (fun x => (matrix x,f x.val.scalar)) signed := by
  intro h
  apply (supplement (fun x => f x.val.scalar)).mp h half
  change f (0 : ℝ) = f (-0)
  rw [neg_zero]

def Fits (n : Nat) : Prop :=
  ∃ tag : Input → Fin n → Bool, Reads (fun x => (matrix x,tag x)) signed

theorem sharp (n : Nat) : Fits n ↔ 1 ≤ n := by
  constructor
  · rintro ⟨tag,h⟩
    cases n with
    | zero =>
      exfalso
      apply (supplement tag).mp h half
      funext i
      exact Fin.elim0 i
    | succ n => exact Nat.succ_pos _
  · intro h
    let tag : Input → Fin n → Bool := fun x _ => bit x
    refine ⟨tag,(supplement tag).mpr ?_⟩
    exact fun x e => bit_diff x (congrFun e ⟨0,h⟩)

theorem twice (x : Input) : opp (opp x) = x := by
  apply Subtype.ext
  let q := x.val
  change EngineeringQuaternion.mk (- -q.scalar) (- -q.vector1) (- -q.vector2) (- -q.vector3) = q
  simp only [neg_neg] <;> rfl

-- Store a sign only on the fibres split by this particular receiver.
-- The equality test on answers is classical, not an executable interface.
variable {Y : Type*}
def selective (b : Input → Y) (x : Input) : Bool := by
  classical
  exact if b x = b (opp x) then false else bit x

theorem selective_exact (b : Input → Y) {D : Type*} {r : Input → D}
    (h : Exact r action) :
    Exact (fun x => (r x, selective b x)) (fun x => (action x,b x)) := by
  classical
  intro x y
  simp only [Prod.mk.injEq, h x y]
  by_cases e : action x = action y
  · rcases (fiber x y).mp ((action_exact x y).mpr e) with rfl | rfl
    · simp
    · by_cases d : b x = b (opp x)
      · have he : selective b x = selective b (opp x) := by
          unfold selective
          rw [twice, ite_eq_left d, ite_eq_left d.symm]
        exact ⟨fun _ => ⟨e,d⟩, fun _ => ⟨e,he⟩⟩
      · have dn : b (opp x) ≠ b x := Ne.symm d
        have he : selective b x ≠ selective b (opp x) := by
          unfold selective
          rw [twice, ite_eq_right d, ite_eq_right dn]
          exact bit_diff x
        exact ⟨fun z => False.elim (he z.2), fun z => False.elim (d z.2)⟩
  · simp [e]

theorem budget {D : Type*} {r : Input → D} (h : Exact r action)
    (b : Input → Y) (n : Nat) :
    (∃ tag : Input → Fin n → Bool,
      Exact (fun x => (r x,tag x)) (fun x => (action x,b x))) ↔
    (∀ x, b x = b (opp x)) ∨ 1 ≤ n := by
  constructor
  · rintro ⟨tag,ht⟩
    cases n with
    | zero =>
      left
      intro x
      have e : tag x = tag (opp x) := funext fun i => Fin.elim0 i
      have a := (action_exact x _).mp (same x).symm
      exact congrArg Prod.snd ((ht x _).mp (Prod.ext ((h x _).mpr a) e))
    | succ n => exact Or.inr (Nat.succ_pos _)
  · rintro (inv | hn)
    · refine ⟨fun _ _ => false, ?_⟩
      intro x y
      have k := (reads_iff r b).mp ((from_action h b).mpr inv)
      exact ⟨fun e => Prod.ext ((h x y).mp (congrArg Prod.fst e))
                               (k x y (congrArg Prod.fst e)),
             fun e => Prod.ext ((h x y).mpr (congrArg Prod.fst e)) rfl⟩
    · refine ⟨fun x _ => selective b x, ?_⟩
      intro x y
      rw [← selective_exact b h x y]
      exact ⟨fun e => Prod.ext (congrArg Prod.fst e)
                         (congrFun (congrArg Prod.snd e) ⟨0,hn⟩),
             fun e => Prod.ext (congrArg Prod.fst e)
                         (funext fun _ => congrArg Prod.snd e)⟩

end
#print axioms selective_exact
#print axioms budget
#print axioms from_action
#print axioms matrix_reads_iff
#print axioms action_exact
#print axioms forced
#print axioms reverse_reuse
#print axioms supplement
#print axioms one_bit_exact
#print axioms scalar_only_fails
#print axioms sharp
end PKCReceiver
