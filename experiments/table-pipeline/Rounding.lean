import Std

namespace LookupRounding

/-- Round a nonnegative distance to a multiple of d, with ties to even. -/
def nearest (x d : Nat) : Nat :=
  let q := x / d
  let r := 2 * (x % d)
  if r < d ∨ (r = d ∧ q % 2 = 0) then d*q else d*(q+1)

/-- In units of 2⁻²³ the intermediate grid has spacing 4 and the output grid has
spacing 8. Classify the two rounding schedules on the integer model. -/
theorem different (n : Nat) :
    nearest (nearest (7*n) 4) 8 ≠ nearest (7*n) 8 ↔ n % 16 = 3 ∨ n % 16 = 13 := by
  have shift (x a : Nat) (d : Nat) (hd : d = 4 ∨ d = 8) :
      nearest (x + 112*a) d = nearest x d + 112*a := by
    rcases hd with rfl | rfl <;> unfold nearest <;> dsimp only <;> split <;> split <;> omega
  let k := n / 16
  let r : Fin 16 := ⟨n % 16, Nat.mod_lt n (by decide)⟩
  have small : ∀ i : Fin 16, nearest (nearest (7*i.val) 4) 8 ≠ nearest (7*i.val) 8 ↔
      i.val = 3 ∨ i.val = 13 := by decide
  have h : 7*n = 7*r.val + 112*k := by simp only [r,k]; omega
  rw [h, shift _ k 4 (by decide), shift _ k 8 (by decide), shift _ k 8 (by decide)]
  exact (not_congr (Nat.add_right_cancel_iff)).trans (small r)

#print axioms different
end LookupRounding
