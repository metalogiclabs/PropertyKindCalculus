import PropertyKindCalculus.FrameReal
open PropertyKindCalculus

namespace ProjectionChecks
variable {n : Nat} {φ R : Type} [CommRing R] {f g : φ}

/-- Leaving a number unchanged implements the target projection precisely when
the target row is the requested source basis row. -/
theorem unchanged_iff (c : FrameChange n R f g) (i j : Fin n) :
    (∀ x : Fin n → R, c.mulVec x j = x i) ↔
      ∀ k, c.entry j k = if i = k then 1 else 0 := by
  constructor
  · intro h k
    simpa [FrameLaws.mulVec_eq_sum, Pi.single_apply, eq_comm] using h (Pi.single k 1)
  · intro h x
    simp [FrameLaws.mulVec_eq_sum, h]

#print axioms unchanged_iff
end ProjectionChecks
