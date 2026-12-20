import PropertyKindCalculus.Tests.Core.QuaternionAgreement
import PropertyKindCalculus.FrameQuaternion
open PropertyKindCalculus PropertyKindCalculus.Tests.QuaternionAgreement

namespace Lifts
-- Use the homogeneous polynomial of #147 over the integers. Each comparison
-- clears its denominator, so it needs neither square roots nor rounding.
def lift : Turn → SpiceQuaternion Int
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨1,0,1,0⟩
  | 2 => ⟨0,0,1,0⟩
  | 3 => ⟨1,0,-1,0⟩
  | 4 => ⟨0,1,0,0⟩
  | 5 => ⟨0,1,0,-1⟩
  | 6 => ⟨0,0,0,1⟩
  | 7 => ⟨0,1,0,1⟩

def signed (t : Turn) (sign : Bool) := if sign then -lift t else lift t

theorem entries : ∀ t : Turn, ∀ sign : Bool, (signed t sign).normSq > 0 ∧
    ∀ i j : Fin 3, (signed t sign).entries i j =
      (signed t sign).normSq * (matrix t).entry i j := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem products : ∀ a b : Turn, ∀ i j : Fin 3,
    ((lift a).mul (lift b)).entries i j =
      ((lift a).normSq * (lift b).normSq) * (matrix (mul a b)).entry i j := by
  decide +kernel
#print axioms entries
#print axioms products
end Lifts
