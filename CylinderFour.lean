import Init

/-! Exact double Roman domination on a cycle of 4 vertices times a path.
Each column lists the vertices in cyclic order. A missing path neighbor
contributes a zero and has no weight. -/
namespace CylinderFour
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
abbrev Label := Fin 4
structure Col where
  x : Label
  y : Label
  z : Label
  t : Label
  deriving DecidableEq

def zero : Col := ⟨0,0,0,0⟩
def wt (a : Col) := a.x.val + a.y.val + a.z.val + a.t.val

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
  vertex b.x b.t b.y a.x c.x = true ∧
  vertex b.y b.x b.z a.y c.y = true ∧
  vertex b.z b.y b.t a.z c.z = true ∧
  vertex b.t b.z b.x a.t c.t = true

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
  | 0 => 12
  | 1 => 11
  | 2 => 7
  | 3 => 3
  | _ => 0

private theorem columnBound : ∀ x y z t : Label, need (x.val + y.val + z.val + t.val) ≤
    rowNeed x t y + rowNeed y x z + rowNeed z y t + rowNeed t z x := by decide

private theorem localBound {a b c : Col} (h : ok a b c) : need (wt b) ≤ wt a + wt c := by
  obtain ⟨hx, hy, hz, ht⟩ := h
  have rx := rowBound _ _ _ _ _ hx
  have ry := rowBound _ _ _ _ _ hy
  have rz := rowBound _ _ _ _ _ hz
  have rt := rowBound _ _ _ _ _ ht
  have hc := columnBound b.x b.y b.z b.t
  unfold wt
  omega

private def wi (a : Col) : Fin 13 := ⟨wt a, by
  have hx := a.x.isLt
  have hy := a.y.isLt
  have hz := a.z.isLt
  have ht := a.t.isLt
  unfold wt
  omega⟩

/- Pj is a lower bound for the scaled excess of a suffix with at least j
additional columns. The offset 20 keeps the certificates in Nat. -/
private def row0_0 : Nat → Nat := fun b => match b with
    | 0 => 46
    | 1 => 44
    | 2 => 34
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_1 : Nat → Nat := fun b => match b with
    | 0 => 44
    | 1 => 40
    | 2 => 32
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_2 : Nat → Nat := fun b => match b with
    | 0 => 40
    | 1 => 36
    | 2 => 28
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_3 : Nat → Nat := fun b => match b with
    | 0 => 36
    | 1 => 34
    | 2 => 24
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_4 : Nat → Nat := fun b => match b with
    | 0 => 34
    | 1 => 34
    | 2 => 22
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_5 : Nat → Nat := fun b => match b with
    | 0 => 34
    | 1 => 32
    | 2 => 22
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_6 : Nat → Nat := fun b => match b with
    | 0 => 32
    | 1 => 28
    | 2 => 22
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_7 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 24
    | 2 => 20
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_8 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 22
    | 2 => 20
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_9 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 22
    | 2 => 20
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_10 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 20
    | 2 => 20
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row0_11 : Nat → Nat := fun b => match b with
    | 0 => 20
    | 1 => 20
    | 2 => 20
    | 3 => 20
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def P0 : Nat → Nat → Nat
  | 0 => row0_0
  | 1 => row0_1
  | 2 => row0_2
  | 3 => row0_3
  | 4 => row0_4
  | 5 => row0_5
  | 6 => row0_6
  | 7 => row0_7
  | 8 => row0_8
  | 9 => row0_9
  | 10 => row0_9
  | 11 => row0_10
  | _ => row0_11
private theorem step0 : ∀ a b c : Fin 13, need b.val ≤ a.val + c.val →
    P0 a.val b.val + 11 ≤ 4 * c.val + P0 b.val c.val := by decide
private theorem stopCert : ∀ a b : Fin 13, need b.val ≤ a.val → P0 a.val b.val ≤ 20 := by decide
private theorem start0 : ∀ b : Fin 13, 33 ≤ 4 * b.val + P0 0 b.val := by decide
private def row1_0 : Nat → Nat := fun b => match b with
    | 0 => 46
    | 1 => 44
    | 2 => 34
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_1 : Nat → Nat := fun b => match b with
    | 0 => 44
    | 1 => 40
    | 2 => 32
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_2 : Nat → Nat := fun b => match b with
    | 0 => 40
    | 1 => 36
    | 2 => 28
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_3 : Nat → Nat := fun b => match b with
    | 0 => 36
    | 1 => 34
    | 2 => 24
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_4 : Nat → Nat := fun b => match b with
    | 0 => 34
    | 1 => 34
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_5 : Nat → Nat := fun b => match b with
    | 0 => 34
    | 1 => 32
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_6 : Nat → Nat := fun b => match b with
    | 0 => 32
    | 1 => 28
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_7 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 24
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_8 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 22
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def row1_9 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 22
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 9
private def P1 : Nat → Nat → Nat
  | 0 => row1_0
  | 1 => row1_1
  | 2 => row1_2
  | 3 => row1_3
  | 4 => row1_4
  | 5 => row1_5
  | 6 => row1_6
  | 7 => row1_7
  | 8 => row1_8
  | 9 => row1_9
  | 10 => row1_9
  | 11 => row1_9
  | _ => row1_9
private theorem step1 : ∀ a b c : Fin 13, need b.val ≤ a.val + c.val →
    P1 a.val b.val + 11 ≤ 4 * c.val + P0 b.val c.val := by decide
private theorem start1 : ∀ b : Fin 13, 33 ≤ 4 * b.val + P1 0 b.val := by decide
private def row2_0 : Nat → Nat := fun b => match b with
    | 0 => 46
    | 1 => 44
    | 2 => 34
    | 3 => 22
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_1 : Nat → Nat := fun b => match b with
    | 0 => 44
    | 1 => 40
    | 2 => 32
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_2 : Nat → Nat := fun b => match b with
    | 0 => 40
    | 1 => 36
    | 2 => 28
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_3 : Nat → Nat := fun b => match b with
    | 0 => 36
    | 1 => 34
    | 2 => 24
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_4 : Nat → Nat := fun b => match b with
    | 0 => 34
    | 1 => 34
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_5 : Nat → Nat := fun b => match b with
    | 0 => 34
    | 1 => 32
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_6 : Nat → Nat := fun b => match b with
    | 0 => 32
    | 1 => 28
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_7 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 24
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_8 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 22
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def row2_9 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 22
    | 2 => 22
    | 3 => 21
    | 4 => 19
    | 5 => 19
    | 6 => 19
    | 7 => 17
    | 8 => 13
    | 9 => 11
    | 10 => 11
    | 11 => 11
    | _ => 11
private def P2 : Nat → Nat → Nat
  | 0 => row2_0
  | 1 => row2_1
  | 2 => row2_2
  | 3 => row2_3
  | 4 => row2_4
  | 5 => row2_5
  | 6 => row2_6
  | 7 => row2_7
  | 8 => row2_8
  | 9 => row2_9
  | 10 => row2_9
  | 11 => row2_9
  | _ => row2_9
private theorem step2 : ∀ a b c : Fin 13, need b.val ≤ a.val + c.val →
    P2 a.val b.val + 11 ≤ 4 * c.val + P1 b.val c.val := by decide
private theorem start2 : ∀ b : Fin 13, 34 ≤ 4 * b.val + P2 0 b.val := by decide

private theorem lower0 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) :
    P0 (wt a) (wt b) + 11 * xs.length ≤ 20 + 4 * cost xs := by
  induction xs generalizing a b with
  | nil =>
    have ht := localBound h.1
    change need (wt b) ≤ wt a + 0 at ht
    simpa [cost] using stopCert (wi a) (wi b) (by simpa using ht)
  | cons c ys ih =>
    have ht := step0 (wi a) (wi b) (wi c) (localBound h.1)
    change P0 (wt a) (wt b) + 11 ≤ 4 * wt c + P0 (wt b) (wt c) at ht
    have hi := ih b c h.2
    simp only [cost,List.length_cons]
    omega
private theorem lower1 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) (hl : 1 ≤ xs.length) :
    P1 (wt a) (wt b) + 11 * xs.length ≤ 20 + 4 * cost xs := by
  cases xs with
  | nil => simp at hl
  | cons c ys =>
    have ht := step1 (wi a) (wi b) (wi c) (localBound h.1)
    change P1 (wt a) (wt b) + 11 ≤ 4 * wt c + P0 (wt b) (wt c) at ht
    have hi := lower0 ys b c h.2
    simp only [cost,List.length_cons]
    omega
private theorem lower2 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) (hl : 2 ≤ xs.length) :
    P2 (wt a) (wt b) + 11 * xs.length ≤ 20 + 4 * cost xs := by
  cases xs with
  | nil => simp at hl
  | cons c ys =>
    have ht := step2 (wi a) (wi b) (wi c) (localBound h.1)
    change P2 (wt a) (wt b) + 11 ≤ 4 * wt c + P1 (wt b) (wt c) at ht
    have hi := lower1 ys b c h.2 (by simp at hl; omega)
    simp only [cost,List.length_cons]
    omega

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance

def value (n : Nat) : Nat := if n = 0 then 0 else if n = 2 then 6 else (11*n+6)/4

theorem lower (xs : List Col) (h : LegalFrom zero xs) : value xs.length ≤ cost xs := by
  cases xs with
  | nil => decide
  | cons b rest =>
    have s0 := start0 (wi b)
    change _ ≤ 4 * wt b + P0 0 (wt b) at s0
    have l0 := lower0 rest zero b h
    change P0 0 (wt b) + 11 * rest.length ≤ 20 + 4 * cost rest at l0
    have s1 := start1 (wi b)
    change _ ≤ 4 * wt b + P1 0 (wt b) at s1
    have l1 := lower1 rest zero b h
    change 1 ≤ rest.length → P1 0 (wt b) + 11 * rest.length ≤ 20 + 4 * cost rest at l1
    have s2 := start2 (wi b)
    change _ ≤ 4 * wt b + P2 0 (wt b) at s2
    have l2 := lower2 rest zero b h
    change 2 ≤ rest.length → P2 0 (wt b) + 11 * rest.length ≤ 20 + 4 * cost rest at l2
    by_cases hs : 2 ≤ rest.length
    · have hh := l2 hs
      simp only [cost, List.length_cons, value]
      split <;> (try split) <;> omega
    · simp only [cost, List.length_cons, value]
      split <;> (try split) <;> omega

/-- Process a block of new columns, remembering the two at its right edge. -/
private def segment (a b : Col) : List Col → Col → Col → Bool
  | [], u, v => decide (a = u ∧ b = v)
  | c::cs, u, v => decide (ok a b c) && segment b c cs u v

private theorem prependSegment (xs : List Col) (a b u v : Col) (ys : List Col)
    (hs : segment a b xs u v = true) (hy : LegalFrom u (v::ys)) :
    LegalFrom a (b::(xs ++ ys)) := by
  induction xs generalizing a b with
  | nil =>
    simp [segment] at hs
    obtain ⟨rfl,rfl⟩ := hs
    exact hy
  | cons c cs ih =>
    simp only [segment, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨hs.1, ih b c hs.2⟩

private theorem costAppend (xs ys : List Col) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih => simp [cost, ih, Nat.add_assoc]

private instance legalDec (a : Col) : (xs : List Col) → Decidable (LegalFrom a xs)
  | [] => isTrue True.intro
  | b :: cs =>
    letI := legalDec b cs
    show Decidable (ok a b (first cs) ∧ LegalFrom b cs) from inferInstance
termination_by structural xs => xs

private theorem repeatBlock (a b : Col) (block tail : List Col)
    (loop : segment a b block a b = true) (ht : LegalFrom a (b::tail)) (k : Nat) :
    ∃ xs, LegalFrom a (b::xs) ∧ xs.length = block.length*k + tail.length ∧
      cost xs = cost block*k + cost tail := by
  induction k with
  | zero => exact ⟨tail, ht, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨ys,hy,hl,hc⟩ := ih
    exact ⟨block ++ ys, prependSegment _ _ _ _ _ _ loop hy,
      by rw [List.length_append, hl, Nat.mul_succ]; omega,
      by rw [costAppend, hc, Nat.mul_succ]; omega⟩

private theorem build (b a v : Col) (pre block tail : List Col)
    (start : segment zero b pre a v = true) (loop : segment a v block a v = true)
    (finish : LegalFrom a (v::tail)) (k : Nat) :
    ∃ xs : List Col, xs.length = block.length*k + (1+pre.length+tail.length) ∧
      LegalFrom zero xs ∧ cost xs = cost block*k + (wt b+cost pre+cost tail) := by
  obtain ⟨ys,hy,hl,hc⟩ := repeatBlock a v block tail loop finish k
  refine ⟨b::(pre++ys), ?_, prependSegment _ _ _ _ _ _ start hy, ?_⟩
  · rw [List.length_cons,List.length_append,hl]; omega
  · simp only [cost,costAppend,hc]; omega

private theorem pattern8 (k : Nat) : ∃ xs : List Col, xs.length = 4*k+8 ∧
    LegalFrom zero xs ∧ cost xs = 11*k+23 :=
  build ⟨0,0,0,3⟩ ⟨0,3,0,0⟩ ⟨0,0,0,2⟩
    [⟨0,3,0,0⟩, ⟨0,0,0,2⟩]
    [⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩]
    [⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern9 (k : Nat) : ∃ xs : List Col, xs.length = 4*k+9 ∧
    LegalFrom zero xs ∧ cost xs = 11*k+26 :=
  build ⟨2,0,2,0⟩ ⟨2,0,2,0⟩ ⟨0,0,0,2⟩
    [⟨0,0,0,2⟩]
    [⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩, ⟨0,0,0,2⟩]
    [⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern10 (k : Nat) : ∃ xs : List Col, xs.length = 4*k+10 ∧
    LegalFrom zero xs ∧ cost xs = 11*k+29 :=
  build ⟨0,3,0,0⟩ ⟨0,3,0,0⟩ ⟨0,0,0,2⟩
    [⟨0,0,0,3⟩, ⟨0,0,0,3⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩]
    [⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩]
    [⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern11 (k : Nat) : ∃ xs : List Col, xs.length = 4*k+11 ∧
    LegalFrom zero xs ∧ cost xs = 11*k+31 :=
  build ⟨0,0,0,3⟩ ⟨0,3,0,0⟩ ⟨0,0,0,2⟩
    [⟨0,3,0,0⟩, ⟨0,0,0,2⟩]
    [⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩]
    [⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩, ⟨0,2,0,0⟩, ⟨0,0,0,3⟩, ⟨0,3,0,0⟩] (by decide) (by decide) (by decide) k

theorem attained (n : Nat) : ∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  by_cases h0 : n = 0
  · subst n
    exact ⟨[], rfl, by decide, rfl⟩
  by_cases h1 : n = 1
  · subst n
    exact ⟨[⟨0,2,0,2⟩], rfl, by decide, rfl⟩
  by_cases h2 : n = 2
  · subst n
    exact ⟨[⟨0,0,0,3⟩, ⟨0,3,0,0⟩], rfl, by decide, rfl⟩
  by_cases h3 : n = 3
  · subst n
    exact ⟨[⟨0,3,0,0⟩, ⟨0,0,0,3⟩, ⟨0,3,0,0⟩], rfl, by decide, rfl⟩
  by_cases h4 : n = 4
  · subst n
    exact ⟨[⟨0,0,0,3⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩], rfl, by decide, rfl⟩
  by_cases h5 : n = 5
  · subst n
    exact ⟨[⟨2,0,2,0⟩, ⟨0,0,0,2⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩], rfl, by decide, rfl⟩
  by_cases h6 : n = 6
  · subst n
    exact ⟨[⟨0,3,0,0⟩, ⟨0,0,0,3⟩, ⟨0,0,0,3⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩], rfl, by decide, rfl⟩
  by_cases h7 : n = 7
  · subst n
    exact ⟨[⟨0,0,0,3⟩, ⟨0,3,0,0⟩, ⟨0,0,0,2⟩, ⟨2,0,2,0⟩, ⟨0,2,0,0⟩, ⟨0,0,0,3⟩, ⟨0,3,0,0⟩], rfl, by decide, rfl⟩
  let k := (n - 8) / 4
  have shape : n = 4*k+8 ∨ n = 4*k+9 ∨ n = 4*k+10 ∨ n = 4*k+11 := by dsimp [k]; omega
  rcases shape with hs | hs | hs | hs
  · obtain ⟨xs,hl,hv,hc⟩ := pattern8 k
    exact ⟨xs, hl.trans hs.symm, hv, by unfold value; split <;> (try split) <;> omega⟩
  · obtain ⟨xs,hl,hv,hc⟩ := pattern9 k
    exact ⟨xs, hl.trans hs.symm, hv, by unfold value; split <;> (try split) <;> omega⟩
  · obtain ⟨xs,hl,hv,hc⟩ := pattern10 k
    exact ⟨xs, hl.trans hs.symm, hv, by unfold value; split <;> (try split) <;> omega⟩
  · obtain ⟨xs,hl,hv,hc⟩ := pattern11 k
    exact ⟨xs, hl.trans hs.symm, hv, by unfold value; split <;> (try split) <;> omega⟩

/-- Minimum weight among all four-valued double Roman labelings. -/
def IsDoubleRomanNumber (n d : Nat) : Prop :=
  (∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = d) ∧
  ∀ xs : List Col, xs.length = n → LegalFrom zero xs → d ≤ cost xs

theorem exactNumber (n : Nat) : IsDoubleRomanNumber n (value n) := by
  refine ⟨attained n, ?_⟩
  intro xs hn h
  rw [← hn]
  exact lower xs h

#check exactNumber
end CylinderFour
