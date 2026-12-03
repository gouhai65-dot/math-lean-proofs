import Cylinder8Phase28
open FrontierBits Cylinder8Upper
namespace Cylinder8Certificate
set_option maxHeartbeats 0
private theorem delta (n : Nat) (hn : 19 ≤ n) :
    value (n+10+1)-value (n+10) = value (n+1)-value n := by
  unfold value
  simp only [if_neg (by omega : ¬ n < 12), if_neg (by omega : ¬ n+1 < 12),
    if_neg (by omega : ¬ n+10 < 12), if_neg (by omega : ¬ n+10+1 < 12)]
  rw [show (n+10-12)%10 = (n-12)%10 by omega,
      show (n+10+1-12)%10 = (n+1-12)%10 by omega]
  omega

theorem certified (n : Nat) : Good 8 24 8 value n := by
  apply periodicGood 8 24 8 19 10 value (by decide) _ delta _ n
  · exact p29.trans ((by decide +kernel : f29 = f19).trans p19.symm)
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
    | 12, _ => exact g12
    | 13, _ => exact g13
    | 14, _ => exact g14
    | 15, _ => exact g15
    | 16, _ => exact g16
    | 17, _ => exact g17
    | 18, _ => exact g18
    | 19, _ => exact g19
    | 20, _ => exact g20
    | 21, _ => exact g21
    | 22, _ => exact g22
    | 23, _ => exact g23
    | 24, _ => exact g24
    | 25, _ => exact g25
    | 26, _ => exact g26
    | 27, _ => exact g27
    | 28, _ => exact g28
    | k+29, h => omega
end Cylinder8Certificate
