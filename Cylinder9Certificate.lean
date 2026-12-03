import Cylinder9Phase8
open FrontierBits Cylinder9Upper
namespace Cylinder9Certificate
set_option maxHeartbeats 0
private theorem delta (n : Nat) (hn : 11 ≤ n) :
    value (n+1+1)-value (n+1) = value (n+1)-value n := by
  unfold value
  simp only [if_neg (by omega : ¬ n < 4), if_neg (by omega : ¬ n+1 < 4), if_neg (by omega : ¬ n+1+1 < 4)]
  simp only [Nat.mod_one, Nat.div_one, Nat.add_zero]
  omega

theorem certified (n : Nat) : Good 9 30 12 value n := by
  apply periodicGood 9 30 12 11 1 value (by decide) _ delta _ n
  · exact p12.trans ((by decide +kernel : f12 = f11).trans p11.symm)
  · intro i
    obtain ⟨i,hi⟩ := i
    match i, hi with
    | 0, _ => exact g0
    | 1, _ => exact g1
    | 2, _ => exact g2
    | 3, _ => exact g3
    | 4, _ => exact g4
    | 5, _ => exact g5
    | 6, _ => exact g6
    | 7, _ => exact g7
    | 8, _ => exact g8
    | 9, _ => exact g9
    | 10, _ => exact g10
    | 11, _ => exact g11
    | k+12, h => omega
end Cylinder9Certificate
