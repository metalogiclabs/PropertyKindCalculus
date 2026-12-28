import Std

/- Changing a receiver. No finiteness, decidable equality or nonemptiness assumptions.
   X is the admissible domain, including any external context. A receiver with
   many questions can return a function. An unavailable record can give none. -/
namespace Change
universe u v w z t
variable {X : Type u} {D : Type v} {A : Type w} {B : Type z}

def Supports (r : X → D) (a : X → A) : Prop :=
  ∀ x y, r x = r y → a x = a y

def Exact (r : X → D) (a : X → A) : Prop :=
  ∀ x y, r x = r y ↔ a x = a y

def Lost (r : X → D) (a : X → A) : Prop :=
  ∃ x y, r x = r y ∧ a x ≠ a y

def Reads (r : X → D) (a : X → A) : Prop :=
  ∃ read : D → Option A, ∀ x, read (r x) = some (a x)

theorem reads_iff (r : X → D) (a : X → A) : Reads r a ↔ Supports r a := by
  classical
  constructor
  · rintro ⟨f,h⟩ x y e
    exact Option.some.inj ((h x).symm.trans ((congrArg f e).trans (h y)))
  · intro h
    refine ⟨fun d => if p : ∃ x, r x = d then some (a p.choose) else none, ?_⟩
    intro x
    have p : ∃ y, r y = r x := ⟨x,rfl⟩
    dsimp only
    rw [dite_eq_left p, h _ x p.choose_spec]

theorem forced_iff (r : X → D) (b : X → B) : ¬ Reads r b ↔ Lost r b := by
  classical
  rw [reads_iff]
  simp [Supports, Lost]

theorem exact_failure (r : X → D) (b : X → B) :
    ¬ Exact r b ↔ Lost r b ∨ Lost b r := by
  have e : Exact r b ↔ Supports r b ∧ Supports b r :=
    ⟨fun h => ⟨fun x y => (h x y).mp, fun x y => (h x y).mpr⟩,
     fun h x y => ⟨h.1 x y,h.2 x y⟩⟩
  rw [e, ← reads_iff, ← reads_iff, ← forced_iff, ← forced_iff]
  constructor
  · intro h
    by_cases hr : Reads r b
    · exact Or.inr (fun hb => h ⟨hr,hb⟩)
    · exact Or.inl hr
  · rintro (h | h) e
    · exact h e.1
    · exact h e.2

-- A representation that is exact for the first use has no hidden reserve.
theorem change_from_exact {r : X → D} {a : X → A} (ha : Exact r a) (b : X → B) :
    (¬ Reads r b ↔ Lost a b) ∧ (Exact r b ↔ Exact a b) := by
  constructor
  · rw [forced_iff]
    constructor
    · rintro ⟨x,y,e,h⟩
      exact ⟨x,y,(ha x y).mp e,h⟩
    · rintro ⟨x,y,e,h⟩
      exact ⟨x,y,(ha x y).mpr e,h⟩
  · exact ⟨fun h x y => (ha x y).symm.trans (h x y),
           fun h x y => (ha x y).trans (h x y)⟩

theorem shared_exact (a : X → A) (b : X → B) :
    (∃ r : X → A, Exact r a ∧ Exact r b) ↔ Exact a b := by
  constructor
  · rintro ⟨r,ha,hb⟩
    exact ((change_from_exact ha b).2).mp hb
  · exact fun h => ⟨a,fun _ _ => Iff.rfl,h⟩

-- The paired answer is the coarsest common sufficient representation:
-- every sufficient alternative can be decoded to it.
theorem joint_iff (r : X → D) (a : X → A) (b : X → B) :
    Reads r (fun x => (a x, b x)) ↔ Reads r a ∧ Reads r b := by
  simp only [reads_iff]
  exact ⟨fun h => ⟨fun x y e => congrArg Prod.fst (h x y e),
                   fun x y e => congrArg Prod.snd (h x y e)⟩,
         fun h x y e => Prod.ext (h.1 x y e) (h.2 x y e)⟩

theorem repair_iff (r : X → D) (extra : X → A) (b : X → B) :
    Reads (fun x => (r x, extra x)) b ↔
      ∀ x y, r x = r y → b x ≠ b y → extra x ≠ extra y := by
  rw [reads_iff]
  constructor
  · intro h x y er ne ee
    exact ne (h x y (Prod.ext er ee))
  · intro h x y e
    exact Classical.byContradiction fun ne =>
      h x y (congrArg Prod.fst e) ne (congrArg Prod.snd e)

-- Any design space (including restricted menus of measurements).
-- A design can be an instrument, a question set, or an encoding.
variable {I : Type t}
def Best (cost : I → Nat) (ok : I → Prop) (i : I) : Prop :=
  ok i ∧ ∀ j, ok j → cost i ≤ cost j

def Minimum (cost : I → Nat) (ok : I → Prop) (n : Nat) : Prop :=
  ∃ i, Best cost ok i ∧ cost i = n

theorem fixed_optimum (c : I → Nat) {P Q : I → Prop} {i : I}
    (_old : Best c P i) {n : Nat} (new : Minimum c Q n) :
    Best c Q i ↔ Q i ∧ c i = n := by
  obtain ⟨j,bj,rfl⟩ := new
  exact ⟨fun h => ⟨h.1,Nat.le_antisymm (h.2 j bj.1) (bj.2 i h.1)⟩,
    fun h => ⟨h.1,fun k hk => Nat.le_trans (Nat.le_of_eq h.2) (bj.2 k hk)⟩⟩

-- A shared minimum exists iff the joint contract can be met at the
-- common optimum cost. No existence of joint solutions is assumed.
theorem common_best_iff (c : I → Nat) (P Q : I → Prop) {m n : Nat}
    (pm : Minimum c P m) (qn : Minimum c Q n) :
    (∃ i, Best c P i ∧ Best c Q i) ↔
      m = n ∧ Minimum c (fun i => P i ∧ Q i) m := by
  obtain ⟨a,ba,rfl⟩ := pm
  obtain ⟨b,bb,rfl⟩ := qn
  constructor
  · rintro ⟨i,h,k⟩
    have e := Nat.le_antisymm (ba.2 i h.1) (h.2 a ba.1)
    have f := Nat.le_antisymm (bb.2 i k.1) (k.2 b bb.1)
    exact ⟨e.trans f.symm,i,⟨⟨h.1,k.1⟩,fun j hj => h.2 j hj.1⟩,e.symm⟩
  · rintro ⟨e,i,hi,ei⟩
    exact ⟨i,⟨hi.1.1,fun j hj => Nat.le_trans (Nat.le_of_eq ei) (ba.2 j hj)⟩,
      ⟨hi.1.2,fun j hj => Nat.le_trans (Nat.le_of_eq (ei.trans e)) (bb.2 j hj)⟩⟩

-- For nested obligations every old optimum is also a new optimum
-- exactly when the best costs coincide.
theorem nested (c : I → Nat) {P Q : I → Prop} (weaker : ∀ i, P i → Q i)
    {i : I} (hi : Best c P i) {n : Nat} (hn : Minimum c Q n) :
    Best c Q i ↔ c i = n := by
  rw [fixed_optimum c hi hn]
  exact ⟨And.right, fun e => ⟨weaker i hi.1,e⟩⟩

#print axioms reads_iff
#print axioms forced_iff
#print axioms exact_failure
#print axioms change_from_exact
#print axioms shared_exact
#print axioms joint_iff
#print axioms repair_iff
#print axioms common_best_iff
#print axioms nested
end Change
