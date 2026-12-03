import Cylinder8Bridge
import Cylinder8Certificate

open Cylinder8Upper
namespace Cylinder8Lower

theorem lower (xs : List Col) (h : LegalFrom zero xs) : value xs.length ≤ cost xs :=
  Cylinder8Bridge.lowerOfCertificate Cylinder8Certificate.certified xs h

/-- Attainment and the matching lower bound for every cylinder length. -/
theorem exactNumber (n : Nat) :
    (∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n) ∧
    (∀ xs : List Col, xs.length = n → LegalFrom zero xs → value n ≤ cost xs) := by
  refine ⟨attained n, ?_⟩
  intro xs hn hv
  simpa only [hn] using lower xs hv

/-- After length twelve, ten additional columns raise the minimum weight by 54. -/
theorem periodicTail (n : Nat) (hn : 12 ≤ n) : value (n+10) = value n + 54 := by
  unfold value
  simp only [if_neg (by omega : ¬ n+10 < 12), if_neg (by omega : ¬ n < 12)]
  rw [show (n+10-12)%10 = (n-12)%10 by omega]
  omega

#check exactNumber
end Cylinder8Lower
