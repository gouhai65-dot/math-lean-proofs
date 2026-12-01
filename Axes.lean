import Std

namespace AxialCircles

/-- Axis restriction of a circle with normalized quadratic coefficient. -/
def restriction (x u w : Rat) : Rat := x*x + u*x + w

theorem constant_of_two_roots (a b u w : Rat) (h : a ≠ b)
    (ha : restriction a u w = 0) (hb : restriction b u w = 0) :
    w = a*b := by
  unfold restriction at ha hb
  have z : (a-b)*(a+b+u) = 0 := by grind
  have lin : a+b+u = 0 := by grind
  grind

/-- Product criterion on the two axes. The coefficient triples quantify over
    all rational monic equations; the paper explains their real-circle interpretation. -/
theorem four_points (a b c d : Rat) (hab : a ≠ b) (hcd : c ≠ d) :
    (∃ u v w : Rat, restriction a u w = 0 ∧ restriction b u w = 0 ∧
                    restriction c v w = 0 ∧ restriction d v w = 0) ↔
      a*b = c*d := by
  constructor
  · rintro ⟨u, v, w, ha, hb, hc, hd⟩
    exact (constant_of_two_roots a b u w hab ha hb).symm.trans
      (constant_of_two_roots c d v w hcd hc hd)
  · intro hp
    refine ⟨-(a+b), -(c+d), a*b, ?_⟩
    unfold restriction
    grind

/-- The diagonal correction for an unordered equal-magnitude pair. -/
theorem diagonal_correction (r e : Int) (he : e = 0 ∨ e = 1) :
    r*r + (r-e)*(r-e) = 2*r*r - 2*r*e + e := by
  grind

end AxialCircles
