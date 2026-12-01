import Init

/- The triangular prism C3 □ P2, with the triangle (a,b,c) joined to
   (d,e,f) by the matching ad, be, cf. Every entry ranges over 0,1,2,3. -/
namespace PrismCounterexample
abbrev Label := Fin 4

def validAt (v x y z : Label) : Bool :=
  if v.val == 0 then
    x.val == 3 || y.val == 3 || z.val == 3 ||
    (x.val == 2 && y.val == 2) || (x.val == 2 && z.val == 2) ||
    (y.val == 2 && z.val == 2)
  else if v.val == 1 then
    decide (2 ≤ x.val) || decide (2 ≤ y.val) || decide (2 ≤ z.val)
  else true

def valid (a b c d e f : Label) : Bool :=
  validAt a b c d && validAt b a c e && validAt c a b f &&
  validAt d e f a && validAt e d f b && validAt f d e c

def weight (a b c d e f : Label) : Nat :=
  a.val + b.val + c.val + d.val + e.val + f.val

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem lower : ∀ a b c d e f : Label,
    valid a b c d e f = true → 6 ≤ weight a b c d e f := by decide

theorem attained :
    valid 3 0 0 0 3 0 = true ∧ weight 3 0 0 0 3 0 = 6 := by decide

/-- With a=3, b=2 and no pendant paths, the bound printed in Theorem 5.1
    is 3 floor(6/5). The ceiling term vanishes. -/
theorem published_bound_fails : ∀ a b c d e f : Label,
    valid a b c d e f = true → 3 * ((3*2)/5) < weight a b c d e f := by
  intro a b c d e f h
  exact Nat.lt_of_lt_of_le (by decide : 3*((3*2)/5) < 6) (lower a b c d e f h)

#check published_bound_fails
end PrismCounterexample
