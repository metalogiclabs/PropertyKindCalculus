/-
# The real-number charts — `LogCarrier ℝ`, and the law of a change of reference

`PropertyKindCalculus.Level` realizes a level numerically through `LogCarrier`, and gives
the `Float` instance, which obeys no exact algebra. `ℝ` is the carrier at which the charts
have their laws. Its instance lives with the `Dimension` library for the reason
`QuantityReal` does: `ℝ` and its logarithms need Mathlib, the one dependency kept out of
the core.

The law stated here is the one a change of reference obeys (`LevelKind.ofRoot_shift`):
within one root and one chart, reading against another reference lowers every level by one
and the same amount, the level of the new reference read against the old one. A change of
reference is therefore itself a level, built by `LevelKind.ofRoot` from two quantities of
the root kind; it is never a number entered by hand.
-/

module

public import PropertyKindCalculus.Level
public import PropertyKindCalculus.Bounds
public import PropertyKindCalculus.QuantityReal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
-- Private scope only: the proof below unfolds `LevelKind.ofRoot`, whose body is sealed in
-- the core library; `import all` gives this file the reduction without exposing it.
import all PropertyKindCalculus.Level

@[expose] public section Blanket

namespace PropertyKindCalculus

/-- **The charts at `ℝ`**: the decadic, natural and binary logarithms of Mathlib. -/
noncomputable instance instLogCarrierReal : LogCarrier ℝ where
  toCarrier := instCarrierReal
  exp10 x := (10 : ℝ) ^ x
  log10 := Real.logb 10
  ln := Real.log
  log2 := Real.logb 2
  ofNat := Nat.cast

namespace LevelKind

/-- **A change of reference is a level.** Changing the reference within one root and chart
lowers every reading by the level of the new reference re the old one. The three
quantities are positive quantities of the root kind; `s` and `s'` name the two
references. -/
theorem ofRoot_shift (root : KindOfProperty) (chart : LevelChart) (s s' : String)
    {ref ref' p : Quantity root ℝ} (h : 0 < ref.magnitude) (h' : 0 < ref'.magnitude)
    (hp : 0 < p.magnitude) :
    ((⟨root, chart, s'⟩ : LevelKind).ofRoot ref' p).magnitude =
      ((⟨root, chart, s⟩ : LevelKind).ofRoot ref p).magnitude -
        ((⟨root, chart, s⟩ : LevelKind).ofRoot ref ref').magnitude := by
  have key (b : ℝ) : Real.logb b (p.magnitude / ref'.magnitude) =
      Real.logb b (p.magnitude / ref.magnitude) - Real.logb b (ref'.magnitude / ref.magnitude) := by
    rw [Real.logb_div hp.ne' h'.ne', Real.logb_div hp.ne' h.ne', Real.logb_div h'.ne' h.ne']
    ring
  have keyLn : Real.log (p.magnitude / ref'.magnitude) =
      Real.log (p.magnitude / ref.magnitude) - Real.log (ref'.magnitude / ref.magnitude) := by
    rw [Real.log_div hp.ne' h'.ne', Real.log_div hp.ne' h.ne', Real.log_div h'.ne' h.ne']
    ring
  rcases chart with r | (_ | _ | _) <;>
    simp only [LevelKind.ofRoot, LogCarrier.logAt, LogCarrier.ln, LogCarrier.log2,
      LogCarrier.log10, LevelChart.base, key, keyLn] <;> ring

/-- The repaired constructor satisfies the all-shifts statement, including on ℝ. -/
theorem about_ref_free_of_add {R : Type} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {k k' : LevelKind} [Carrier R] (add : ∀ a b : R, Carrier.add a b = a + b) (d : R)
    (c x : Quantity k.toKind R) (g : Quantity k.gainKind R)
    (c' x' : Quantity k'.toKind R) (g' : Quantity k'.gainKind R)
    (hc : c'.magnitude = c.magnitude - d) (hg : g'.magnitude = g.magnitude)
    (hx : x'.magnitude = x.magnitude - d) :
    (k.about c g).Mem x ↔ (k'.about c' g').Mem x' := by
  rw [LevelKind.mem_about, LevelKind.mem_about]
  simp only [add, ← sub_eq_add_neg]
  have endpoints (u v w : R) :
      (u - w ≤ v ∧ v ≤ u + w) ↔ (u - v ≤ w ∧ v - u ≤ w) :=
    and_congr sub_le_comm sub_le_iff_le_add'.symm
  rw [endpoints, endpoints c'.magnitude x'.magnitude g'.magnitude, hc, hx, hg,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

end LevelKind

end PropertyKindCalculus

end Blanket
