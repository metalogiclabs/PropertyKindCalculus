import PropertyKindCalculus.QuaternionReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- Only the *diagonal* product law is needed. The engineering product
   is fixed in advance. This result cannot justify that choice of product. -/
namespace LiftCheck
open PropertyKindCalculus
noncomputable section
theorem unit_root (x : EngineeringQuaternion ℝ) (hx : x.normSq = 1) :
    ∃ y : EngineeringQuaternion ℝ, y.normSq = 1 ∧ y.mul y = x := by
  rcases x with ⟨a,b,c,d⟩
  change a*a + b*b + c*c + d*d = 1 at hx
  have h : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  rcases h.eq_or_lt with h0 | h0
  · have hb : b = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg d]
    have hd : d = 0 := by nlinarith
    refine ⟨⟨0,1,0,0⟩, ?_, ?_⟩
    · simp [EngineeringQuaternion.normSq]
    · simp [EngineeringQuaternion.mul, ← h0, hb, hc, hd]
  · let t := Real.sqrt (2 + 2*a)
    have hp : 0 < 2 + 2*a := by linarith
    have ht : 0 < t := Real.sqrt_pos.2 hp
    have ht2 : t^2 = 2 + 2*a := Real.sq_sqrt hp.le
    have ht3 : a * t^2 = a * (2 + 2*a) := congrArg (fun z : ℝ => a * z) ht2
    refine ⟨⟨(1+a)/t,b/t,c/t,d/t⟩, ?_, ?_⟩
    · simp only [EngineeringQuaternion.normSq]
      field_simp
      nlinarith
    · simp only [EngineeringQuaternion.mul, EngineeringQuaternion.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · field_simp
        nlinarith
      · field_simp
        nlinarith [congrArg (fun z : ℝ => b*z) ht2]
      · field_simp
        nlinarith [congrArg (fun z : ℝ => c*z) ht2]
      · field_simp
        nlinarith [congrArg (fun z : ℝ => d*z) ht2]

theorem neg_square (s : SpiceQuaternion ℝ) : (-s).mul (-s) = s.mul s := by
  let t : SpiceQuaternion ℝ := ⟨-s.scalar,-s.vector1,-s.vector2,-s.vector3⟩
  change t.mul t = _
  simp [t, SpiceQuaternion.mul]

theorem unique_lift (F : EngineeringQuaternion ℝ → SpiceQuaternion ℝ)
    (rep : ∀ (y : EngineeringQuaternion ℝ) (hy : y.normSq = 1), (F y).Represents (y.toMatrix hy))
    (sq : ∀ y, y.normSq = 1 → F (y.mul y) = (F y).mul (F y))
    (x : EngineeringQuaternion ℝ) (hx : x.normSq = 1) :
    F x = x.toSpice := by
  obtain ⟨y, hy, rfl⟩ := unit_root x hx
  rw [sq y hy, EngineeringQuaternion.toSpice_mul]
  rcases SpiceQuaternion.same_matrix (y.represents_toMatrix hy) (rep y hy) with e | e
  · rw [e]
  · rw [e, neg_square]

theorem unique_product (F : EngineeringQuaternion ℝ → SpiceQuaternion ℝ)
    (rep : ∀ (y : EngineeringQuaternion ℝ) (hy : y.normSq = 1), (F y).Represents (y.toMatrix hy))
    (prod : ∀ y z, y.normSq = 1 → z.normSq = 1 → F (y.mul z) = (F y).mul (F z))
    (x : EngineeringQuaternion ℝ) (hx : x.normSq = 1) :
    F x = x.toSpice :=
  unique_lift F rep (fun y hy => prod y y hy hy) x hx

end
#print axioms unit_root
#print axioms unique_lift
#print axioms unique_product
end LiftCheck
