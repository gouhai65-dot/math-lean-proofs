import Init

namespace CubicCaps

/-- Integer representative of the norm form used in both constructions. -/
def quad (d x y : Int) : Int := x * x - d * (y * y)

/-- The exact identity underlying the boundary-direction argument. -/
theorem quadAlongLine (d x y t u v : Int) :
    quad d (x + t*u) (y + t*v) - quad d x y =
        t*t * quad d u v + (2*t)*(x*u - d*(y*v)) := by
  grind [quad]

/-- If the two first-order products vanish modulo p, a further point on the
same horizontal section forces the quadratic term to vanish modulo p. -/
theorem boundaryDivisibility (p d x y t u v : Int)
    (hx : p ∣ x*u) (hy : p ∣ y*v)
    (hs : p ∣ quad d (x+t*u) (y+t*v) - quad d x y) :
    p ∣ t*t * quad d u v := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hs
  refine ⟨c - (2*t)*(a-d*b), ?_⟩
  have h := quadAlongLine d x y t u v
  grind

/-- For a prime divisor p, the nonzero direction and nonzero parameter rule
out a second residue on this horizontal section. The prime-divisor property
and the nonzero norms appear explicitly as hypotheses. -/
theorem boundaryNoThird (p d x y t u v : Int)
    (primeDivisor : ∀ a b : Int, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (hx : p ∣ x*u) (hy : p ∣ y*v)
    (ht : ¬ p ∣ t) (hdir : ¬ p ∣ quad d u v) :
    ¬ p ∣ quad d (x+t*u) (y+t*v) - quad d x y := by
  intro h
  have hh := boundaryDivisibility p d x y t u v hx hy h
  rcases primeDivisor (t*t) (quad d u v) hh with hsq | hq
  · rcases primeDivisor t t hsq with h1 | h2
    · exact ht h1
    · exact ht h2
  · exact hdir hq

#check quadAlongLine
#check boundaryDivisibility
#check boundaryNoThird

end CubicCaps
