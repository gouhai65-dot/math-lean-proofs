import Init

/-! Exact double Roman domination number of C₃ □ Pₙ for every positive n.
A list in path order stores one triple of labels per triangle. At each vertex
the other two entries in its own column and the entries in the same row of
adjacent columns are exactly its neighbors. A missing end column contributes
three zeros; these cannot serve as defending neighbors. -/
namespace CylinderThree

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

abbrev Label := Fin 4
structure Col where
  x : Label
  y : Label
  z : Label

def zero : Col := ⟨0,0,0⟩
def wt (b : Col) := b.x.val + b.y.val + b.z.val

/-- The test counts distinct neighbor positions carrying a 2. -/
def two (x : Label) : Nat := if x.val == 2 then 1 else 0
def vertex (v p q l r : Label) : Bool :=
  if v.val == 0 then
    p.val == 3 || q.val == 3 || l.val == 3 || r.val == 3 ||
    decide (2 ≤ two p + two q + two l + two r)
  else if v.val == 1 then
    decide (2 ≤ p.val) || decide (2 ≤ q.val) ||
    decide (2 ≤ l.val) || decide (2 ≤ r.val)
  else true

def ok (a b c : Col) : Prop :=
  vertex b.x b.y b.z a.x c.x = true ∧
  vertex b.y b.z b.x a.y c.y = true ∧
  vertex b.z b.x b.y a.z c.z = true

def first : List Col → Col
  | [] => zero
  | a :: _ => a

def LegalFrom (prev : Col) : List Col → Prop
  | [] => True
  | b :: rest => ok prev b (first rest) ∧ LegalFrom b rest

def cost : List Col → Nat
  | [] => 0
  | b :: rest => wt b + cost rest

/-- External weight needed by one vertex after using its two triangle neighbors. -/
private def rowNeed (v p q : Label) : Nat :=
  let residual := (2 - v.val) - ((p.val - 1) + (q.val - 1))
  if residual == 0 then 0 else residual + 1

private theorem rowBound : ∀ v p q l r : Label,
    vertex v p q l r = true → rowNeed v p q ≤ l.val + r.val := by decide

private def need : Nat → Nat
  | 0 => 9
  | 1 => 8
  | 2 => 4
  | _ => 0

private theorem triangleBound : ∀ x y z : Label,
    need (x.val + y.val + z.val) ≤
      rowNeed x y z + rowNeed y z x + rowNeed z x y := by decide

private theorem localBound {a b c : Col} (h : ok a b c) :
    need (wt b) ≤ wt a + wt c := by
  obtain ⟨hx, hy, hz⟩ := h
  have h₁ := rowBound _ _ _ _ _ hx
  have h₂ := rowBound _ _ _ _ _ hy
  have h₃ := rowBound _ _ _ _ _ hz
  have ht := triangleBound b.x b.y b.z
  unfold wt
  omega

/-- Pair potential. The three inequalities below check every entry used in
the induction, independently of how the table was found. -/
private def phi (a b : Nat) : Nat :=
  match a with
  | 0 => match b with
    | 0 => 3
    | 1 => 4
    | 2 => 4
    | 3 => 4
    | 4 => 5
    | 5 => 5
    | 6 => 5
    | 7 => 6
    | 8 => 7
    | _ => 7
  | 1 => match b with
    | 0 => 4
    | 1 => 4
    | 2 => 4
    | 3 => 5
    | 4 => 5
    | 5 => 5
    | 6 => 6
    | 7 => 7
    | 8 => 7
    | _ => 8
  | 2 => match b with
    | 0 => 2
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 4
    | 5 => 5
    | 6 => 6
    | 7 => 7
    | 8 => 8
    | _ => 9
  | 3 => b + 1
  | 4 => b + 2
  | 5 => b + 3
  | 6 => b + 3
  | 7 => b + 4
  | 8 => b + 5
  | _ => b + 5

private theorem startCert : ∀ a b : Fin 10, need a.val ≤ b.val →
    phi a.val b.val + 4 ≤ a.val + b.val + 2 := by decide

private theorem stepCert : ∀ a b c : Fin 10, need b.val ≤ a.val + c.val →
    phi b.val c.val + 2 ≤ phi a.val b.val + c.val := by decide

private theorem endCert : ∀ a b : Fin 10, need b.val ≤ a.val →
    4 ≤ phi a.val b.val := by decide

private def weightIndex (a : Col) : Fin 10 :=
  ⟨wt a, by
    have hx := a.x.isLt
    have hy := a.y.isLt
    have hz := a.z.isLt
    unfold wt
    omega⟩

private theorem suffixBound (rest : List Col) (a b : Col)
    (h : LegalFrom a (b :: rest)) :
    4 + 2 * rest.length ≤ phi (wt a) (wt b) + cost rest := by
  induction rest generalizing a b with
  | nil =>
    have ht := localBound h.1
    have he := endCert (weightIndex a) (weightIndex b)
    change need (wt b) ≤ wt a + 0 at ht
    simpa [cost] using he (by simpa using ht)
  | cons c tail ih =>
    have ht := localBound h.1
    have hs := stepCert (weightIndex a) (weightIndex b) (weightIndex c) ht
    change phi (wt b) (wt c) + 2 ≤ phi (wt a) (wt b) + wt c at hs
    have hi := ih b c h.2
    simp only [List.length_cons, cost]
    omega

def value : Nat → Nat
  | 0 => 0
  | 1 => 3
  | k + 2 => 2 * (k + 2) + 2

theorem lower (xs : List Col) (h : LegalFrom zero xs) :
    value xs.length ≤ cost xs := by
  match xs with
  | [] => decide
  | [a] =>
    have ht := localBound h.1
    change need (wt a) ≤ 0 at ht
    have small : ∀ k : Fin 10, need k.val ≤ 0 → 3 ≤ k.val := by decide
    simpa [value, cost] using small (weightIndex a) ht
  | a :: b :: rest =>
    have ht := localBound h.1
    change need (wt a) ≤ 0 + wt b at ht
    have hs := startCert (weightIndex a) (weightIndex b) (by simpa using ht)
    change phi (wt a) (wt b) + 4 ≤ wt a + wt b + 2 at hs
    have hi := suffixBound rest a b h.2
    simp only [List.length_cons, value, cost]
    omega

/-- The nonzero entry rotates through the three rows. -/
private def next (i : Fin 3) : Fin 3 :=
  if i.val == 0 then 1 else if i.val == 1 then 2 else 0
private def mark (i : Fin 3) (strong : Bool) : Col :=
  let v : Label := if strong then 3 else 2
  if i.val == 0 then ⟨v,0,0⟩ else if i.val == 1 then ⟨0,v,0⟩ else ⟨0,0,v⟩

private theorem markWt : ∀ i : Fin 3, ∀ s : Bool,
    wt (mark i s) = (if s then 3 else 2) := by decide

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance

private theorem endOK : ∀ i : Fin 3, ∀ s : Bool,
    ok (mark i s) (mark (next i) true) zero := by decide
private theorem startOK : ∀ i : Fin 3, ∀ s : Bool,
    ok zero (mark i true) (mark (next i) s) := by decide
private theorem midOK : ∀ i : Fin 3, ∀ s t : Bool,
    ok (mark i s) (mark (next i) false) (mark (next (next i)) t) := by decide

private def tailCols (i : Fin 3) : Nat → List Col
  | 0 => [mark i true]
  | k+1 => mark i false :: tailCols (next i) k

private theorem tailHead (i : Fin 3) (k : Nat) :
    first (tailCols i k) = mark i (k == 0) := by cases k <;> rfl

private theorem tailLegal (k : Nat) (i : Fin 3) (s : Bool) :
    LegalFrom (mark i s) (tailCols (next i) k) := by
  induction k generalizing i s with
  | zero => exact ⟨endOK i s, True.intro⟩
  | succ k ih =>
    constructor
    · simp only [tailHead]
      exact midOK i s (k == 0)
    · exact ih (next i) false

private theorem tailSize (k : Nat) (i : Fin 3) :
    (tailCols i k).length = k + 1 ∧ cost (tailCols i k) = 2*k + 3 := by
  induction k generalizing i with
  | zero => simp [tailCols, cost, markWt]
  | succ k ih =>
    obtain ⟨hl,hc⟩ := ih (next i)
    simp [tailCols, cost, hl, hc, markWt] <;> omega

theorem attained (n : Nat) : ∃ xs : List Col,
    xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  match n with
  | 0 => exact ⟨[], rfl, True.intro, rfl⟩
  | 1 => exact ⟨[mark 0 true], rfl, ⟨by decide, True.intro⟩, rfl⟩
  | k+2 =>
    refine ⟨mark 0 true :: tailCols (next 0) k, ?_, ⟨?_, tailLegal k 0 true⟩, ?_⟩
    · simp [(tailSize k (next 0)).1]
    · rw [tailHead]
      exact startOK 0 (k == 0)
    · simp [cost, markWt, (tailSize k (next 0)).2, value] <;> omega

/-- d is the minimum weight among all four-valued labelings of the n triangles. -/
def IsDoubleRomanNumber (n d : Nat) : Prop :=
  (∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = d) ∧
  ∀ xs : List Col, xs.length = n → LegalFrom zero xs → d ≤ cost xs

theorem exactNumber (n : Nat) : IsDoubleRomanNumber n (value n) := by
  refine ⟨attained n, ?_⟩
  intro xs hn h
  rw [← hn]
  exact lower xs h

theorem triangle : IsDoubleRomanNumber 1 3 := exactNumber 1

theorem cylinder (n : Nat) (hn : 2 ≤ n) : IsDoubleRomanNumber n (2*n + 2) := by
  match n with
  | 0 | 1 => omega
  | k+2 => exact exactNumber (k+2)

#check triangle
#check cylinder
end CylinderThree
