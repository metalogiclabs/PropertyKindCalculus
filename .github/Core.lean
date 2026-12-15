module

@[expose] public section

namespace FrameRecovery

/-- The result on unreachable records is immaterial. -/
theorem recovery_iff {X D Y : Type} [Nonempty Y] (save : X → D) (answer : X → Y) :
    (∃ read : D → Y, ∀ x, read (save x) = answer x) ↔
      ∀ x y, save x = save y → answer x = answer y := by
  classical
  constructor
  · rintro ⟨read, h⟩ x y e
    exact (h x).symm.trans ((congrArg read e).trans (h y))
  · intro h
    refine ⟨fun d => if p : ∃ x, save x = d then answer p.choose else Classical.ofNonempty, ?_⟩
    intro x
    have p : ∃ y, save y = save x := ⟨x, rfl⟩
    dsimp only
    rw [dite_eq_left p]
    exact h _ _ p.choose_spec

/-- Alongside an existing record the extra field only has to separate conflicting
answers inside the same record. A question can be any permitted continuation. -/
theorem supplement_iff {X D T Q Y : Type} [Nonempty Y] (save : X → D)
    (extra : X → T) (answer : X → Q → Y) :
    (∃ read : D × T → Q → Y, ∀ x, read (save x, extra x) = answer x) ↔
      ∀ x y, save x = save y → extra x = extra y → ∀ q, answer x q = answer y q := by
  rw [recovery_iff (fun x => (save x, extra x)) answer]
  simp only [Prod.mk.injEq, and_imp, funext_iff]

/-- A record of two workers stores only a tag and a projection of the pooled
reading. The two readings can vary independently in every world. No linearity
is required of the decoder, the projection or the tag. -/
theorem pooled_iff {W X Y D T : Type} [Add X] [Zero X] [Add Y] [Zero Y]
    (A B : W → X → Y) (tag : W → T) (project : X → D)
    (x0 : ∀ x : X, x + 0 = x) (zeroX : ∀ x : X, 0 + x = x)
    (y0 : ∀ y : Y, y + 0 = y) (zeroY : ∀ y : Y, 0 + y = y)
    (a0 : ∀ w, A w 0 = 0) (b0 : ∀ w, B w 0 = 0)
    (add : ∀ w x y, A w (x + y) = A w x + A w y) :
    (∃ read : T → D → Y, ∀ w x y, read (tag w) (project (x + y)) = A w x + B w y) ↔
      (∀ w, A w = B w) ∧
      (∀ w, ∃ read : D → Y, ∀ x, read (project x) = A w x) ∧
      (∀ w v, tag w = tag v → A w = A v) := by
  constructor
  · rintro ⟨read, h⟩
    have left (w : W) (x : X) : read (tag w) (project x) = A w x := by
      have e := h w x 0
      rw [x0, b0, y0] at e
      exact e
    refine ⟨?_, fun w => ⟨read (tag w), left w⟩, ?_⟩
    · intro w
      funext x
      have e := h w 0 x
      rw [zeroX, a0, zeroY, left] at e
      exact e
    · intro w v eq
      funext x
      rw [← left w, ← left v, eq]
  · rintro ⟨same, enough, agree⟩
    classical
    refine ⟨fun t => if p : ∃ w, tag w = t then (enough p.choose).choose else fun _ => 0, ?_⟩
    intro w x y
    have p : ∃ v, tag v = tag w := ⟨w, rfl⟩
    dsimp only
    rw [dite_eq_left p, (enough p.choose).choose_spec, agree _ _ p.choose_spec, add, ← same w]

/-- On a wire with slots a,b, the answer is b under XY and a under YX. -/
def height {R : Type} (yx : Bool) (a b : R) : R := if yx then a else b

/-- A fixed tag of the order works on every input exactly when it separates
the two orders. For a nontrivial carrier this requires at least two values. -/
theorem order_iff {T R : Type} (lo hi : R) (hne : lo ≠ hi) (tag : Bool → T) :
    (∃ read : T → R → R → R, ∀ s a b, read (tag s) a b = height s a b) ↔
      tag false ≠ tag true := by
  constructor
  · rintro ⟨read, h⟩ e
    have eq := h false lo hi
    rw [e, h] at eq
    exact hne eq
  · intro h
    classical
    refine ⟨fun t a b => if t = tag true then a else b, ?_⟩
    intro s a b
    cases s <;> simp [height, h]

/-- If the tag may also depend on the readings, it need only separate unequal pairs. -/
theorem adaptive_order_iff {T R : Type} (tag : Bool → R → R → T) :
    (∃ read : (R × R) × T → R, ∀ s a b, read ((a,b),tag s a b) = height s a b) ↔
      ∀ a b, a ≠ b → tag false a b ≠ tag true a b := by
  constructor
  · rintro ⟨read, h⟩ a b ne e
    have eq := h false a b
    rw [e, h] at eq
    exact ne eq
  · intro h
    classical
    refine ⟨fun p => if p.2 = tag true p.1.1 p.1.2 then p.1.1 else p.1.2, ?_⟩
    intro s a b
    by_cases e : a = b
    · subst b
      cases s <;> simp [height]
    · cases s <;> simp [height, h a b e]


/-- Conflicts include loops. A loop says no tag of the world alone can work. -/
def conflict {X W D Y : Type} (world : X → W) (save : X → D) (answer : X → Y)
    (w v : W) : Prop :=
  ∃ x y, world x = w ∧ world y = v ∧ save x = save y ∧ answer x ≠ answer y

theorem static_iff {X W D T Y : Type} [Nonempty Y] (world : X → W)
    (save : X → D) (answer : X → Y) (tag : W → T) :
    (∃ read : D × T → Y, ∀ x, read (save x, tag (world x)) = answer x) ↔
      ∀ w v, conflict world save answer w v → tag w ≠ tag v := by
  rw [recovery_iff (fun x => (save x, tag (world x))) answer]
  constructor
  · rintro h _ _ ⟨x,y,rfl,rfl,e,ne⟩ t
    exact ne (h x y (Prod.ext e t))
  · intro h x y e
    apply Classical.byContradiction
    intro n
    exact h _ _ ⟨x,y,rfl,rfl,congrArg Prod.fst e,n⟩ (congrArg Prod.snd e)

/-- With no loop, a coarsest valid static tag exists precisely when
compatibility is transitive. Its classes are the compatibility classes. -/
theorem coarsest_iff {W : Type} (ok : W → W → Prop) (refl : ∀ w, ok w w)
    (symm : ∀ w v, ok w v → ok v w) :
    (∃ code : W → (W → Prop), (∀ w v, code w = code v → ok w v) ∧
      ∀ (T : Type) (tag : W → T) (_ : ∀ w v, tag w = tag v → ok w v),
        ∀ w v, tag w = tag v → code w = code v) ↔
    (∀ a b c, ok a b → ok b c → ok a c) := by
  classical
  constructor
  · rintro ⟨code,safe,least⟩
    have collapse (a b : W) (h : ok a b) : code a = code b := by
      let tag := fun x : W => if x = a ∨ x = b then (true,a) else (false,x)
      apply least (Bool × W) tag
      · intro w v eq
        unfold tag at eq
        split at eq <;> split at eq
        · rename_i hw hv
          rcases hw with rfl | rfl <;> rcases hv with rfl | rfl <;>
            first | apply refl | exact h | exact symm _ _ h
        · simp at eq
        · simp at eq
        · have e : w = v := congrArg Prod.snd eq
          exact e ▸ refl w
      · simp [tag]
    exact fun a b c hab hbc => safe a c ((collapse a b hab).trans (collapse b c hbc))
  · intro trans
    have equal (w v : W) (h : ok w v) : ok w = ok v := by
      funext u
      exact propext ⟨trans v w u (symm w v h), trans w v u h⟩
    refine ⟨ok, ?_, fun _ tag safe w v e => equal w v (safe w v e)⟩
    intro w v e
    rw [e]
    exact refl v


namespace Cycle

/-- Five inclinations, represented by sine and cosine numerators over 5.
For position (0,p,0), five times the reference height is sineNumerator * p. -/
def sn (w : Fin 5) : Int := match w.val with
  | 0 => -5 | 1 => -3 | 2 => 0 | 3 => 3 | _ => 5

def cs (w : Fin 5) : Int := match w.val with
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 4 | _ => 0

theorem rotations : ∀ w, cs w * cs w + sn w * sn w = 25 := by decide

/-- Each world permits two positive amplitudes. -/
def amp (w : Fin 5) (side : Bool) : Nat := (if side then (w.val+1)%5 else w.val)+1

def z (w : Fin 5) (s : Bool) : Int := sn w * (amp w s : Int)

def safe {T : Type} (tag : Fin 5 → Bool → T) : Prop :=
  ∀ w v s t, amp w s = amp v t → tag w s = tag v t → z w s = z v t

theorem decodes_iff {T : Type} (tag : Fin 5 → Bool → T) :
    (∃ read : Nat × T → Int, ∀ w s, read (amp w s, tag w s) = z w s) ↔ safe tag := by
  constructor
  · rintro ⟨r,h⟩ w v s t e f
    rw [← h, ← h, e, f]
  · intro h
    have p := (recovery_iff (fun x : Fin 5 × Bool => (amp x.1 x.2, tag x.1 x.2))
      (fun x => z x.1 x.2)).mpr
    obtain ⟨r,hr⟩ := p (fun x y e => h _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
    exact ⟨r,fun w s => hr (w,s)⟩

theorem two_static_impossible (tag : Fin 5 → Bool) : ¬ safe (fun w _ => tag w) := by
  intro h
  have edge (i j : Fin 5) (a : amp i true = amp j false)
      (b : z i true ≠ z j false) : tag i ≠ tag j := fun e => b (h _ _ _ _ a e)
  have e₀ := edge 0 1 (by decide) (by decide)
  have e₁ := edge 1 2 (by decide) (by decide)
  have e₂ := edge 2 3 (by decide) (by decide)
  have e₃ := edge 3 4 (by decide) (by decide)
  have e₄ := edge 4 0 (by decide) (by decide)
  revert e₀ e₁ e₂ e₃ e₄
  generalize tag 0 = a, tag 1 = b, tag 2 = c, tag 3 = d, tag 4 = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def color (w : Fin 5) : Fin 3 := if w.val = 4 then 2 else if w.val % 2 = 0 then 0 else 1
theorem three_static : safe (fun w _ => color w) := by unfold safe; decide
theorem two_adaptive : safe (fun _ side => side) := by unfold safe; decide
theorem constant_impossible : ¬ safe (fun _ _ => ()) := by unfold safe; decide

end Cycle


namespace Inclinations

/-- World i is a rotation around X. The sine is m/(m+1), the cosine (2i+1)/(m+1). -/
def m (i : Nat) := 2 * i * (i+1)
theorem unit_circle (i : Nat) : (2*i+1)^2 + (m i)^2 = (m i+1)^2 := by
  unfold m
  grind

theorem strict {i j : Nat} (h : i < j) : m i < m j :=
  Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)

theorem distinct {i j y : Nat} (pos : 0 < y)
    (e : m i * y * (m j + 1) = m j * y * (m i + 1)) : i = j := by
  have e' : m i * y = m j * y := by grind
  have eq := Nat.eq_of_mul_eq_mul_right pos e'
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim ((Nat.ne_of_lt (strict h)) eq)
  · exact h
  · exact False.elim ((Nat.ne_of_lt (strict h)) eq.symm)

variable {n : Nat}

/-- The sender can be either endpoint of a permitted pair.
Only a single coordinate of a point on the unit circle is observed. -/
structure Sample (E : Fin n → Fin n → Prop) where
  i : Fin n
  j : Fin n
  allowed : i = j ∨ E i j
  side : Bool

variable {E : Fin n → Fin n → Prop}

def world (x : Sample E) : Fin n := if x.side then x.j else x.i
def slot (i j : Fin n) := j.val + n*i.val + 1

theorem slot_injective {i j k l : Fin n} (e : slot i j = slot k l) : i = k ∧ j = l := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have a := congrArg (· / n) (Nat.succ.inj e)
  have b := congrArg (· % n) (Nat.succ.inj e)
  simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt,
    Nat.div_eq_of_lt l.isLt, Nat.zero_add] at a
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at b
  exact ⟨Fin.ext a, Fin.ext b⟩

/-- A single rational y coordinate, with x=(2t+1)/(m t+1) by unit_circle. -/
def point (x : Sample E) : Nat × Nat :=
  let t := slot x.i x.j
  (m t, m t+1)

theorem positive (x : Sample E) : 0 < (point x).1 :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)

/-- Even equality as rational numbers, allowing different encodings,
forces equality of the endpoint pair. -/
theorem same_point {x y : Sample E}
    (e : (point x).1 * (point y).2 = (point y).1 * (point x).2) :
    x.i = y.i ∧ x.j = y.j := by
  apply slot_injective
  apply distinct (y := 1) (by decide)
  simp only [Nat.mul_one]
  exact e

def valid (x : Sample E) (out : Nat × Nat) : Prop :=
  0 < out.2 ∧ out.1 * ((m (world x).val + 1) * (point x).2) =
    m (world x).val * (point x).1 * out.2

/-- The decoder may return any numerator and positive denominator with the
correct value. Equality of representations is never required. -/
theorem identifies {x y : Sample E} (eq : point x = point y) {p : Nat × Nat}
    (a : valid x p) (b : valid y p) : world x = world y := by
  have ax := a.2
  have by' := b.2
  rw [← eq] at by'
  have cancel : m (world x).val * (point x).1 * (m (world y).val + 1) * p.2 =
      m (world y).val * (point x).1 * (m (world x).val + 1) * p.2 := by
    rw [Nat.mul_right_comm _ _ p.2, ← ax, Nat.mul_right_comm _ (m (world x).val + 1) p.2,
        ← by']
    grind
  exact Fin.ext (distinct (positive x) (Nat.eq_of_mul_eq_mul_right a.1 cancel))

/-- For every finite graph, static metadata for a single requested reference
height is exactly a coloring. Include diagonal samples for isolated worlds. -/
theorem height_iff_coloring (E : Fin n → Fin n → Prop) {T : Type} (tag : Fin n → T) :
    (∃ read : (Nat × Nat) × T → Nat × Nat,
      ∀ x : Sample E, valid x (read (point x, tag (world x)))) ↔
    (∀ i j, E i j → i ≠ j → tag i ≠ tag j) := by
  constructor
  · rintro ⟨read,h⟩ i j edge ne same
    let a : Sample E := ⟨i,j,.inr edge,false⟩
    let b : Sample E := ⟨i,j,.inr edge,true⟩
    have e : (point a, tag (world a)) = (point b, tag (world b)) := Prod.ext rfl same
    have ax := h a
    rw [e] at ax
    exact ne (identifies (x := a) (y := b) rfl ax (h b))
  · intro color
    let answer := fun x : Sample E =>
      (m (world x).val * (point x).1, (m (world x).val+1) * (point x).2)
    have recov := recovery_iff (fun x : Sample E => (point x, tag (world x))) answer
    have good : ∀ x y : Sample E, (point x, tag (world x)) = (point y, tag (world y)) →
        answer x = answer y := by
      rintro ⟨i,j,h,s⟩ ⟨k,l,h₂,t⟩ e
      have p := congrArg Prod.fst e
      dsimp only at p
      have pair := same_point (x := (⟨i,j,h,s⟩ : Sample E))
        (y := (⟨k,l,h₂,t⟩ : Sample E)) (by rw [p])
      have e₁ : i = k := pair.1
      have e₂ : j = l := pair.2
      subst k l
      rcases h with eq | edge
      · subst j
        simp [answer, point, world]
      · by_cases eq : i = j
        · subst j
          simp [answer, point, world]
        · have bad := color i j edge eq
          cases s <;> cases t <;> simp [world, bad, Ne.symm bad] at e <;> rfl
    obtain ⟨read, hr⟩ := recov.mpr good
    refine ⟨read, fun x => ?_⟩
    rw [hr]
    exact ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),rfl⟩

/-- The sender knows its own world and the point. It can recover the endpoint
bit on non-diagonal samples, and send false on the diagonal. -/
theorem adaptive_bit (E : Fin n → Fin n → Prop) :
    ∃ send : Fin n → Nat × Nat → Bool, ∃ read : (Nat × Nat) × Bool → Nat × Nat,
      ∀ x : Sample E, valid x (read (point x, send (world x) (point x))) := by
  let bit := fun x : Sample E => decide (world x = x.j)
  have pair : ∀ x y : Sample E, point x = point y → x.i = y.i ∧ x.j = y.j := by
    intro x y eq
    apply same_point
    rw [eq]
  have enc := recovery_iff (fun x : Sample E => (world x, point x)) bit
  have he : ∀ x y : Sample E, (world x,point x) = (world y,point y) → bit x = bit y := by
    intro x y e
    obtain ⟨hw,hp⟩ := Prod.mk.inj e
    unfold bit
    rw [hw, (pair x y hp).2]
  obtain ⟨send,hs⟩ := enc.mpr he
  have dec := recovery_iff (fun x : Sample E => (point x, bit x)) (fun x => (world x).val)
  have hd : ∀ x y : Sample E, (point x,bit x) = (point y,bit y) →
      (world x).val = (world y).val := by
    intro x y e
    obtain ⟨hp,hb⟩ := Prod.mk.inj e
    obtain ⟨hi,hj⟩ := pair x y hp
    have law (z : Sample E) : world z = if bit z then z.j else z.i := by
      unfold bit world
      cases z.side <;> simp
    rw [law x, law y, hi, hj, hb]
  obtain ⟨which,hw⟩ := dec.mpr hd
  refine ⟨fun w p => send (w,p), fun q =>
    (m (which q) * q.1.1, (m (which q) + 1) * q.1.2), ?_⟩
  intro x
  dsimp only
  rw [hs,hw]
  exact ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),rfl⟩

end Inclinations

end FrameRecovery
