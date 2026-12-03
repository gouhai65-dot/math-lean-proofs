import FrontierBits
import WiderCylinderWitnesses

/-! Numerical frontier certificate for circumference 6. The checks use kernel
reduction of natural-number bit operations. -/
open FrontierBits Cylinder6Upper
namespace Cylinder6Certificate
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem delta (n : Nat) (hn : 10 ≤ n) :
    value (n+3+1)-value (n+3) = value (n+1)-value n := by
  unfold value
  simp only [if_neg (by omega : ¬ n < 1), if_neg (by omega : ¬ n+1 < 1),
    if_neg (by omega : ¬ n+3 < 1), if_neg (by omega : ¬ n+3+1 < 1)]
  rw [show (n+3-1)%3 = (n-1)%3 by omega,
      show (n+3+1-1)%3 = (n+1-1)%3 by omega]
  omega

theorem certified (n : Nat) : Good 6 24 8 value n :=
  periodicGood 6 24 8 10 3 value (by decide)
    (by decide +kernel) delta (by decide +kernel) n
end Cylinder6Certificate
