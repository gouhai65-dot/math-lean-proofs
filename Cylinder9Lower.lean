import Cylinder9Bridge
import Cylinder9Certificate

open Cylinder9Upper
namespace Cylinder9Lower

theorem lower (xs : List Col) (h : LegalFrom zero xs) : value xs.length ≤ cost xs :=
  Cylinder9Bridge.lowerOfCertificate Cylinder9Certificate.certified xs h

/-- Attainment and the matching lower bound for every cylinder length. -/
theorem exactNumber (n : Nat) :
    (∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n) ∧
    (∀ xs : List Col, xs.length = n → LegalFrom zero xs → value n ≤ cost xs) := by
  refine ⟨attained n, ?_⟩
  intro xs hn hv
  simpa only [hn] using lower xs hv

/-- Closed form for the minimum weight from length four onward. -/
theorem linearTail (n : Nat) (hn : 4 ≤ n) : value n = 6*n+4 := by
  unfold value
  simp only [if_neg (by omega : ¬ n < 4), Nat.mod_one, Nat.div_one, Nat.add_zero]
  change 28+6*(n-4) = 6*n+4
  omega

#check exactNumber
end Cylinder9Lower
