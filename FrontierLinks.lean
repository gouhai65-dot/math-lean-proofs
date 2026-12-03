import FrontierBits
namespace FrontierBits

theorem stepProfile {m cap k : Nat} {v : Nat → Nat} {f a next : Nat}
    (n : Nat) (old : profiles m cap k v n = f) (step : advance m f = a)
    (norm : normalize m cap (v (n+1)-v n) a = next) :
    profiles m cap k v (n+1) = next := by
  simp only [profiles, old, step, norm]

theorem stepGood {m cap k : Nat} {v : Nat → Nat} {f a : Nat} (n : Nat)
    (old : profiles m cap k v n = f) (step : advance m f = a)
    (term : f &&& terminal m (band k) = 0)
    (carry : a &&& budget m (band (v (n+1)-v n)) = 0) : Good m cap k v n := by
  simp only [Good, old, step, term, carry, and_self]

/-- Rewrite a transfer fold once with independently certified row masks. -/
def transferWith (m : Nat) (M : Nat → D → Nat) (x : Nat) :=
  (List.range m).foldl (fun v j =>
    edgeRow (edgeRow v (64*5^j) (M j) (M ((j+m-1)%m)))
      (64*5^j) (M j) (M ((j+1)%m)))
    ((List.range m).foldl (fun v j => insertRow v (64*5^j) (M j)) x)

end FrontierBits
