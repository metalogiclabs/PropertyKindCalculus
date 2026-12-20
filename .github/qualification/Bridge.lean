module
public import PropertyKindCalculus.Tests.Core.FrameAgreement
public import PropertyKindCalculus.Tests.Core.Conformance
public import PropertyKindCalculus.Uncertainty.RobustConformance
import all PropertyKindCalculus.Frame
@[expose] public section
open PropertyKindCalculus PropertyKindCalculus.FrameChange
open PropertyKindCalculus.Conformance
namespace Joint
variable {I X R T Y : Type} {n : Nat} {f g : Frame}
  [DecidableEq I] [DecidableEq Y] [Zero R] [Add R] [Mul R]

/-- Interpret an arbitrary allowed measurement through #150's reconstruction. -/
def simulated (a : (I → X) → FrameChange n R f g) (b : I → X)
    (undo : FrameChange n R g f) (setting : T → I → X)
    (measure : T → ((Fin n → R) → Fin n → R) → Y) (order : List I) (t : T) : Y :=
  measure t (predict a b undo order (setting t))

/-- The computed plan replaces a manually supplied separating reading.
The two readers need not share intermediate stages. -/
theorem automatic {a c : (I → X) → FrameChange n R f g} {b : I → X}
    {p q : List I} (ha : ByStages a b p) (hc : ByStages c b q)
    (undo : FrameChange n R g f) (right : ∀ v, (a b).mulVec (undo.mulVec v) = v)
    (base : (c b).mulVec = (a b).mulVec)
    (single : ∀ i u, (c (fun j => if j = i then u else b j)).mulVec =
      (a (fun j => if j = i then u else b j)).mulVec)
    {catalogue : List (List I)} (listed : q ∈ catalogue)
    (setting : T → I → X) (measure : T → ((Fin n → R) → Fin n → R) → Y)
    {pool ts : List T}
    (found : plan (simulated a b undo setting measure) (fun l => l) p catalogue pool = some ts)
    (pass : ∀ t ∈ ts, measure t (c (setting t)).mulVec = measure t (a (setting t)).mulVec) :
    q = p ∧ ∀ (x : I → X) {k : KindOfProperty} (z : InFrame f .vector k (Fin n → R)),
      InFrame.toFrameVector (c x) z = InFrame.toFrameVector (a x) z := by
  have cr : ∀ v, (c b).mulVec (undo.mulVec v) = v := by rw [base]; exact right
  have forced (x : I → X) : (c x).mulVec = predict a b undo q x := by
    funext v
    rw [← hc.predict_eq undo cr x v]
    simp only [predict, base, single]
  have ref (x : I → X) : (a x).mulVec = predict a b undo p x :=
    (funext (ha.predict_eq undo right x)).symm
  have same : q = p := by
    apply (plan_some found).2.1 q listed
    intro t h
    unfold simulated
    rw [← forced, ← ref]
    exact pass t h
  refine ⟨same, ?_⟩
  intro x k z
  simp only [InFrame.toFrameVector, forced, same, ref]

/-- The baseline once and one full-action check per nonbaseline slot value. -/
def anchors [DecidableEq X] (b : I → X) (slots : List I) (levels : List X) : List (I → X) :=
  b :: slots.flatMap fun i =>
    (levels.filter fun u => decide (u ≠ b i)).map fun u j => if j = i then u else b j

theorem full [DecidableEq X] {a c : (I → X) → FrameChange n R f g} {b : I → X}
    {p q : List I} (ha : ByStages a b p) (hc : ByStages c b q)
    (undo : FrameChange n R g f) (right : ∀ v, (a b).mulVec (undo.mulVec v) = v)
    {slots : List I} {levels : List X} (si : ∀ i, i ∈ slots) (sx : ∀ x, x ∈ levels)
    (checked : ∀ x ∈ anchors b slots levels, (c x).mulVec = (a x).mulVec)
    {catalogue : List (List I)} (listed : q ∈ catalogue)
    (setting : T → I → X) (measure : T → ((Fin n → R) → Fin n → R) → Y)
    {pool ts : List T}
    (found : plan (simulated a b undo setting measure) (fun l => l) p catalogue pool = some ts)
    (pass : ∀ t ∈ ts, measure t (c (setting t)).mulVec = measure t (a (setting t)).mulVec) :
    q = p ∧ ∀ (x : I → X) {k : KindOfProperty} (z : InFrame f .vector k (Fin n → R)),
      InFrame.toFrameVector (c x) z = InFrame.toFrameVector (a x) z := by
  refine automatic ha hc undo right (checked b (by simp [anchors])) ?_ listed setting measure found pass
  intro i u
  apply checked
  by_cases e : u = b i
  · have eq : (fun j => if j = i then u else b j) = b := by
      funext j
      split
      · subst j; exact e
      · rfl
    rw [eq]; simp [anchors]
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i, si i, List.mem_map.mpr ⟨u, by simp [sx u, e], rfl⟩⟩)

open PropertyKindCalculus.Tests.FrameAgreement
open PropertyKindCalculus.Tests.Conformance (Probe orders probes pairs covered)

def active (t : Probe) (i : Fin 3) := decide (i ∈ t.1)
def measure (t : Probe) (act : Vec → Vec) := act (basis 0) t.2
def model := simulated reader off undo active measure
set_option maxHeartbeats 4000000 in
theorem one : plan model (fun l => l) order orders probes = some [(order, 2)] := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem two : plan model (fun l => l) order orders pairs = some [([1,2],1), ([0,1],1)] := by decide +kernel

theorem integrated {c : (Fin 3 → Bool) → FrameChange 3 Int ⟨"a"⟩ ⟨"b"⟩}
    {q : List (Fin 3)} (hc : ByStages c off q) (perm : order.Perm q)
    (checks : ∀ x ∈ anchors off order [false,true], (c x).mulVec = (reader x).mulVec)
    (pass : ∀ t ∈ [(([1,2],1) : Probe), ([0,1],1)],
       measure t (c (active t)).mulVec = measure t (reader (active t)).mulVec) :
    q = order ∧ ∀ (x : Fin 3 → Bool) {k : KindOfProperty} (z : InFrame ⟨"a"⟩ .vector k Vec),
      InFrame.toFrameVector (c x) z = InFrame.toFrameVector (reader x) z := by
  exact full staged hc undo inverse (by decide) (by decide) checks (covered perm) active measure two pass

example := integrated staged (.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
#print axioms full
#print axioms integrated
end Joint

namespace Joint
open PropertyKindCalculus.Uncertainty.RobustConformance
variable {I X R T : Type} {n : Nat} {f g : Frame} {k : KindOfProperty}
  [DecidableEq I] [Zero R] [Add R] [Mul R]

-- The noisy reading is used to identify the order. Only the full
-- anchor actions are still exact. No stage matching hypothesis.
def design (a : (I → X) → FrameChange n R f g) (b : I → X)
    (undo : FrameChange n R g f) (setting : T → I → X)
    (measure : T → ((Fin n → R) → Fin n → R) → Prediction k)
    (p : List I) (catalogue : List (List I)) (pool : List T) :
    Design k (List I) T (List I) :=
  ⟨simulated a b undo setting measure, id, p, catalogue, pool⟩

theorem robust {a c : (I → X) → FrameChange n R f g} {b : I → X}
    {p q : List I} (ha : ByStages a b p) (hc : ByStages c b q)
    (undo : FrameChange n R g f) (right : ∀ v, (a b).mulVec (undo.mulVec v) = v)
    (base : (c b).mulVec = (a b).mulVec)
    (single : ∀ i u, (c (fun j => if j = i then u else b j)).mulVec =
      (a (fun j => if j = i then u else b j)).mulVec)
    {catalogue : List (List I)} (listed : q ∈ catalogue)
    (setting : T → I → X) (measure : T → ((Fin n → R) → Fin n → R) → Prediction k)
    {pool ts : List T} {budget : Nat} {cap e : Quantity k Nat}
    (found : select (design a b undo setting measure p catalogue pool) budget cap = some (e, ts))
    (pass : ∀ t ∈ ts, ∃ y, (window (measure t (c (setting t)).mulVec) e).Mem y ∧
      (window (measure t (a (setting t)).mulVec) e).Mem y) :
    q = p ∧ ∀ (x : I → X) {kind : KindOfProperty} (z : InFrame f .vector kind (Fin n → R)),
      InFrame.toFrameVector (c x) z = InFrame.toFrameVector (a x) z := by
  have cr : ∀ v, (c b).mulVec (undo.mulVec v) = v := by rw [base]; exact right
  have forced (x : I → X) : (c x).mulVec = predict a b undo q x := by
    funext v
    rw [← hc.predict_eq undo cr x v]
    simp only [predict, base, single]
  have ref (x : I → X) : (a x).mulVec = predict a b undo p x :=
    (funext (ha.predict_eq undo right x)).symm
  have same : q = p := by
    apply (optimal found).2.2.1 q listed
    intro t h
    simp only [design, simulated, ← forced, ← ref]
    exact pass t h
  refine ⟨same, ?_⟩
  intro x kind z
  simp only [InFrame.toFrameVector, forced, same, ref]

theorem ratio : 2028805 * (41973581 * 5^61 : Nat) < 1000 * (1744 * 5^72) ∧
    1000 * (1744 * 5^72 : Nat) < 2028806 * (41973581 * 5^61) := by decide +kernel
#print axioms robust
end Joint
