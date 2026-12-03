import FrontierBits
import WiderCylinderWitnesses

/-! Numerical frontier certificate for circumference 7. The checks use kernel
reduction of natural-number bit operations. -/
open FrontierBits Cylinder7Upper
namespace Cylinder7Certificate
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem delta (n : Nat) (hn : 11 ≤ n) :
    value (n+2+1)-value (n+2) = value (n+1)-value n := by
  unfold value
  simp only [if_neg (by omega : ¬ n < 5), if_neg (by omega : ¬ n+1 < 5),
    if_neg (by omega : ¬ n+2 < 5), if_neg (by omega : ¬ n+2+1 < 5)]
  rw [show (n+2-5)%2 = (n-5)%2 by omega,
      show (n+2+1-5)%2 = (n+1-5)%2 by omega]
  omega

theorem certified (n : Nat) : Good 7 24 8 value n :=
  periodicGood 7 24 8 11 2 value (by decide)
    (by decide +kernel) delta (by decide +kernel) n
end Cylinder7Certificate
