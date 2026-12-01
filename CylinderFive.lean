import Init

/-! Exact double Roman domination on a cycle of 5 vertices times a path.
Each column lists the vertices in cyclic order. A missing path neighbor
contributes a zero and has no weight. -/
namespace CylinderFive
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
abbrev Label := Fin 4
structure Col where
  x : Label
  y : Label
  z : Label
  t : Label
  u : Label
  deriving DecidableEq

def zero : Col := ⟨0,0,0,0,0⟩
def wt (a : Col) := a.x.val + a.y.val + a.z.val + a.t.val + a.u.val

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
  vertex b.x b.u b.y a.x c.x = true ∧
  vertex b.y b.x b.z a.y c.y = true ∧
  vertex b.z b.y b.t a.z c.z = true ∧
  vertex b.t b.z b.u a.t c.t = true ∧
  vertex b.u b.t b.x a.u c.u = true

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
  | 0 => 15
  | 1 => 14
  | 2 => 10
  | 3 => 6
  | 4 => 4
  | 5 => 2
  | _ => 0

private theorem columnBound : ∀ x y z t u : Label, need (x.val + y.val + z.val + t.val + u.val) ≤
    rowNeed x u y + rowNeed y x z + rowNeed z y t + rowNeed t z u + rowNeed u t x := by decide

private theorem localBound {a b c : Col} (h : ok a b c) : need (wt b) ≤ wt a + wt c := by
  obtain ⟨hx, hy, hz, ht, hu⟩ := h
  have rx := rowBound _ _ _ _ _ hx
  have ry := rowBound _ _ _ _ _ hy
  have rz := rowBound _ _ _ _ _ hz
  have rt := rowBound _ _ _ _ _ ht
  have ru := rowBound _ _ _ _ _ hu
  have hc := columnBound b.x b.y b.z b.t b.u
  unfold wt
  omega

private def wi (a : Col) : Fin 16 := ⟨wt a, by
  have hx := a.x.isLt
  have hy := a.y.isLt
  have hz := a.z.isLt
  have ht := a.t.isLt
  have hu := a.u.isLt
  unfold wt
  omega⟩

/- Pj is a lower bound for the scaled excess of a suffix with at least j
additional columns. The offset 20 keeps the certificates in Nat. -/
private def row0_0 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 29
    | 2 => 26
    | 3 => 23
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_1 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 29
    | 2 => 26
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_2 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 28
    | 2 => 25
    | 3 => 22
    | 4 => 21
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_3 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 27
    | 2 => 24
    | 3 => 22
    | 4 => 21
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_4 : Nat → Nat := fun b => match b with
    | 0 => 27
    | 1 => 26
    | 2 => 23
    | 3 => 22
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_5 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 26
    | 2 => 22
    | 3 => 22
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_6 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 25
    | 2 => 22
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_7 : Nat → Nat := fun b => match b with
    | 0 => 25
    | 1 => 24
    | 2 => 22
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_8 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 23
    | 2 => 22
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_9 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 23
    | 2 => 22
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_10 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 22
    | 2 => 20
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_11 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 22
    | 2 => 20
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_12 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 20
    | 2 => 20
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row0_13 : Nat → Nat := fun b => match b with
    | 0 => 20
    | 1 => 20
    | 2 => 20
    | 3 => 20
    | 4 => 20
    | 5 => 20
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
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
  | 10 => row0_10
  | 11 => row0_11
  | 12 => row0_11
  | 13 => row0_11
  | 14 => row0_12
  | _ => row0_13
private theorem step0 : ∀ a b c : Fin 16, need b.val ≤ a.val + c.val →
    P0 a.val b.val + 3 ≤ 1 * c.val + P0 b.val c.val := by decide
private theorem stopCert : ∀ a b : Fin 16, need b.val ≤ a.val → P0 a.val b.val ≤ 20 := by decide
private theorem start0 : ∀ b : Fin 16, 25 ≤ 1 * b.val + P0 0 b.val := by decide
private def row1_0 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 29
    | 2 => 26
    | 3 => 23
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_1 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 29
    | 2 => 26
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_2 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 28
    | 2 => 25
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_3 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 27
    | 2 => 24
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_4 : Nat → Nat := fun b => match b with
    | 0 => 27
    | 1 => 26
    | 2 => 23
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_5 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 26
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_6 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 25
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_7 : Nat → Nat := fun b => match b with
    | 0 => 25
    | 1 => 24
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_8 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 23
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_9 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 23
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_10 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 22
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
private def row1_11 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 22
    | 2 => 22
    | 3 => 22
    | 4 => 21
    | 5 => 21
    | 6 => 20
    | 7 => 20
    | 8 => 20
    | 9 => 20
    | 10 => 19
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 18
    | _ => 17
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
  | 10 => row1_10
  | 11 => row1_11
  | 12 => row1_11
  | 13 => row1_11
  | 14 => row1_11
  | _ => row1_11
private theorem step1 : ∀ a b c : Fin 16, need b.val ≤ a.val + c.val →
    P1 a.val b.val + 3 ≤ 1 * c.val + P0 b.val c.val := by decide
private theorem start1 : ∀ b : Fin 16, 25 ≤ 1 * b.val + P1 0 b.val := by decide
private def row2_0 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 29
    | 2 => 26
    | 3 => 23
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_1 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 28
    | 2 => 25
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_2 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 27
    | 2 => 24
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_3 : Nat → Nat := fun b => match b with
    | 0 => 27
    | 1 => 26
    | 2 => 23
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_4 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 26
    | 2 => 23
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_5 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 25
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_6 : Nat → Nat := fun b => match b with
    | 0 => 25
    | 1 => 24
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_7 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 23
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_8 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 23
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_9 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 22
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row2_10 : Nat → Nat := fun b => match b with
    | 0 => 22
    | 1 => 22
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 21
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def P2 : Nat → Nat → Nat
  | 0 => row2_0
  | 1 => row2_0
  | 2 => row2_1
  | 3 => row2_2
  | 4 => row2_3
  | 5 => row2_4
  | 6 => row2_5
  | 7 => row2_6
  | 8 => row2_7
  | 9 => row2_8
  | 10 => row2_9
  | 11 => row2_10
  | 12 => row2_10
  | 13 => row2_10
  | 14 => row2_10
  | _ => row2_10
private theorem step2 : ∀ a b c : Fin 16, need b.val ≤ a.val + c.val →
    P2 a.val b.val + 3 ≤ 1 * c.val + P1 b.val c.val := by decide
private theorem start2 : ∀ b : Fin 16, 26 ≤ 1 * b.val + P2 0 b.val := by decide
private def row3_0 : Nat → Nat := fun b => match b with
    | 0 => 31
    | 1 => 30
    | 2 => 27
    | 3 => 24
    | 4 => 23
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_1 : Nat → Nat := fun b => match b with
    | 0 => 30
    | 1 => 29
    | 2 => 26
    | 3 => 23
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_2 : Nat → Nat := fun b => match b with
    | 0 => 29
    | 1 => 28
    | 2 => 26
    | 3 => 23
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_3 : Nat → Nat := fun b => match b with
    | 0 => 28
    | 1 => 27
    | 2 => 25
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_4 : Nat → Nat := fun b => match b with
    | 0 => 27
    | 1 => 27
    | 2 => 24
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_5 : Nat → Nat := fun b => match b with
    | 0 => 27
    | 1 => 26
    | 2 => 23
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_6 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 26
    | 2 => 23
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_7 : Nat → Nat := fun b => match b with
    | 0 => 26
    | 1 => 25
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_8 : Nat → Nat := fun b => match b with
    | 0 => 25
    | 1 => 24
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_9 : Nat → Nat := fun b => match b with
    | 0 => 24
    | 1 => 23
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def row3_10 : Nat → Nat := fun b => match b with
    | 0 => 23
    | 1 => 23
    | 2 => 22
    | 3 => 22
    | 4 => 22
    | 5 => 22
    | 6 => 21
    | 7 => 21
    | 8 => 21
    | 9 => 20
    | 10 => 20
    | 11 => 19
    | 12 => 19
    | 13 => 19
    | 14 => 19
    | _ => 19
private def P3 : Nat → Nat → Nat
  | 0 => row3_0
  | 1 => row3_1
  | 2 => row3_2
  | 3 => row3_3
  | 4 => row3_4
  | 5 => row3_5
  | 6 => row3_6
  | 7 => row3_7
  | 8 => row3_8
  | 9 => row3_9
  | 10 => row3_10
  | 11 => row3_10
  | 12 => row3_10
  | 13 => row3_10
  | 14 => row3_10
  | _ => row3_10
private theorem step3 : ∀ a b c : Fin 16, need b.val ≤ a.val + c.val →
    P3 a.val b.val + 3 ≤ 1 * c.val + P2 b.val c.val := by decide
private theorem start3 : ∀ b : Fin 16, 27 ≤ 1 * b.val + P3 0 b.val := by decide

private theorem lower0 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) :
    P0 (wt a) (wt b) + 3 * xs.length ≤ 20 + 1 * cost xs := by
  induction xs generalizing a b with
  | nil =>
    have ht := localBound h.1
    change need (wt b) ≤ wt a + 0 at ht
    simpa [cost] using stopCert (wi a) (wi b) (by simpa using ht)
  | cons c ys ih =>
    have ht := step0 (wi a) (wi b) (wi c) (localBound h.1)
    change P0 (wt a) (wt b) + 3 ≤ 1 * wt c + P0 (wt b) (wt c) at ht
    have hi := ih b c h.2
    simp only [cost,List.length_cons]
    omega
private theorem lower1 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) (hl : 1 ≤ xs.length) :
    P1 (wt a) (wt b) + 3 * xs.length ≤ 20 + 1 * cost xs := by
  cases xs with
  | nil => simp at hl
  | cons c ys =>
    have ht := step1 (wi a) (wi b) (wi c) (localBound h.1)
    change P1 (wt a) (wt b) + 3 ≤ 1 * wt c + P0 (wt b) (wt c) at ht
    have hi := lower0 ys b c h.2
    simp only [cost,List.length_cons]
    omega
private theorem lower2 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) (hl : 2 ≤ xs.length) :
    P2 (wt a) (wt b) + 3 * xs.length ≤ 20 + 1 * cost xs := by
  cases xs with
  | nil => simp at hl
  | cons c ys =>
    have ht := step2 (wi a) (wi b) (wi c) (localBound h.1)
    change P2 (wt a) (wt b) + 3 ≤ 1 * wt c + P1 (wt b) (wt c) at ht
    have hi := lower1 ys b c h.2 (by simp at hl; omega)
    simp only [cost,List.length_cons]
    omega
private theorem lower3 (xs : List Col) (a b : Col) (h : LegalFrom a (b::xs)) (hl : 3 ≤ xs.length) :
    P3 (wt a) (wt b) + 3 * xs.length ≤ 20 + 1 * cost xs := by
  cases xs with
  | nil => simp at hl
  | cons c ys =>
    have ht := step3 (wi a) (wi b) (wi c) (localBound h.1)
    change P3 (wt a) (wt b) + 3 ≤ 1 * wt c + P2 (wt b) (wt c) at ht
    have hi := lower2 ys b c h.2 (by simp at hl; omega)
    simp only [cost,List.length_cons]
    omega

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance
private def mateEntry (v p q : Label) : Label := Fin.ofNat 4 (rowNeed v p q)
private theorem mateVal : ∀ v p q : Label, (mateEntry v p q).val = rowNeed v p q := by decide
private def mate (b : Col) : Col := ⟨mateEntry b.x b.u b.y, mateEntry b.y b.x b.z, mateEntry b.z b.y b.t, mateEntry b.t b.z b.u, mateEntry b.u b.t b.x⟩
private theorem obstruction : ∀ x y z t u : Label, let a : Col := ⟨x,y,z,t,u⟩; wt a = 4 → 4 ≤ wt (mate a) ∧ (wt (mate a) = 4 → ¬ ok a (mate a) zero) := by decide
private theorem pairLower (a b : Col) (h : LegalFrom zero [a,b]) : 9 ≤ wt a + wt b := by
  have h₁ := localBound h.1
  have h₂ := localBound h.2.1
  change need (wt a) ≤ 0 + wt b at h₁
  change need (wt b) ≤ wt a + 0 at h₂
  have sums : ∀ x y : Fin 16, need x.val ≤ y.val → need y.val ≤ x.val → 9 ≤ x.val + y.val ∨ x.val = 4 ∧ y.val = 4 := by decide
  rcases sums (wi a) (wi b) (by simpa using h₁) (by simpa using h₂) with done | ⟨ha,hb⟩
  · exact done
  change wt a = 4 at ha
  change wt b = 4 at hb
  have ho := obstruction a.x a.y a.z a.t a.u ha
  change 4 ≤ wt (mate a) ∧ (wt (mate a) = 4 → ¬ ok a (mate a) zero) at ho
  obtain ⟨hx,hy,hz,ht,hu⟩ := h.1
  have rx := rowBound _ _ _ _ _ hx
  change rowNeed a.x a.u a.y ≤ 0 + b.x.val at rx
  have ry := rowBound _ _ _ _ _ hy
  change rowNeed a.y a.x a.z ≤ 0 + b.y.val at ry
  have rz := rowBound _ _ _ _ _ hz
  change rowNeed a.z a.y a.t ≤ 0 + b.z.val at rz
  have rt := rowBound _ _ _ _ _ ht
  change rowNeed a.t a.z a.u ≤ 0 + b.t.val at rt
  have ru := rowBound _ _ _ _ _ hu
  change rowNeed a.u a.t a.x ≤ 0 + b.u.val at ru
  have hm := ho.1
  simp only [wt,mate,mateVal] at hm hb
  have he : b = mate a := by
    cases b
    congr 1 <;> apply Fin.ext <;> simp_all only [mate,mateVal,Nat.zero_add] <;> omega
  subst b
  exact False.elim (ho.2 (by change wt (mate a) = 4; simpa [wt,mate,mateVal] using hb) h.2.1)

def value (n : Nat) : Nat := if n = 0 then 0 else if n ≤ 3 then 3*n+3 else 3*n+4

theorem lower (xs : List Col) (h : LegalFrom zero xs) : value xs.length ≤ cost xs := by
  cases xs with
  | nil => decide
  | cons b rest =>
    have s0 := start0 (wi b)
    change _ ≤ 1 * wt b + P0 0 (wt b) at s0
    have l0 := lower0 rest zero b h
    change P0 0 (wt b) + 3 * rest.length ≤ 20 + 1 * cost rest at l0
    have s1 := start1 (wi b)
    change _ ≤ 1 * wt b + P1 0 (wt b) at s1
    have l1 := lower1 rest zero b h
    change 1 ≤ rest.length → P1 0 (wt b) + 3 * rest.length ≤ 20 + 1 * cost rest at l1
    have s2 := start2 (wi b)
    change _ ≤ 1 * wt b + P2 0 (wt b) at s2
    have l2 := lower2 rest zero b h
    change 2 ≤ rest.length → P2 0 (wt b) + 3 * rest.length ≤ 20 + 1 * cost rest at l2
    have s3 := start3 (wi b)
    change _ ≤ 1 * wt b + P3 0 (wt b) at s3
    have l3 := lower3 rest zero b h
    change 3 ≤ rest.length → P3 0 (wt b) + 3 * rest.length ≤ 20 + 1 * cost rest at l3
    have one : rest.length = 0 → 6 ≤ wt b + cost rest := by
      intro he
      cases rest with
      | nil =>
        have ht := localBound h.1
        change need (wt b) ≤ 0 at ht
        have hh : ∀ b : Fin 16, need b.val ≤ 0 → 6 ≤ b.val := by decide
        simpa [cost] using hh (wi b) ht
      | cons c cs => simp at he
    have twoCols : rest.length = 1 → 9 ≤ wt b + cost rest := by
      intro he
      cases rest with
      | nil => simp at he
      | cons c cs =>
        cases cs with
        | nil => simpa [cost] using pairLower b c h
        | cons d ds => simp at he
    by_cases hs : 3 ≤ rest.length
    · have hh := l3 hs
      simp only [cost, List.length_cons, value]
      split <;> (try split) <;> omega
    · by_cases ht : rest.length = 0
      · have hh := one ht
        simpa [value, cost, ht] using hh
      · by_cases hu : rest.length = 1
        · have hh := twoCols hu
          simpa [value, cost, hu] using hh
        · have he : rest.length = 2 := by omega
          have hh := l2 (by omega)
          simp [value,cost,he]
          omega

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

private theorem pattern7 (k : Nat) : ∃ xs : List Col, xs.length = 5*k+7 ∧
    LegalFrom zero xs ∧ cost xs = 15*k+25 :=
  build ⟨0,0,2,0,3⟩ ⟨0,3,0,0,0⟩ ⟨0,0,0,3,0⟩
    [⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩]
    [⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩]
    [⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern8 (k : Nat) : ∃ xs : List Col, xs.length = 5*k+8 ∧
    LegalFrom zero xs ∧ cost xs = 15*k+28 :=
  build ⟨2,0,3,0,0⟩ ⟨0,0,0,0,3⟩ ⟨0,3,0,0,0⟩
    [⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩]
    [⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩]
    [⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern9 (k : Nat) : ∃ xs : List Col, xs.length = 5*k+9 ∧
    LegalFrom zero xs ∧ cost xs = 15*k+31 :=
  build ⟨3,0,0,2,0⟩ ⟨0,0,3,0,0⟩ ⟨0,0,0,0,3⟩
    [⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩]
    [⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩]
    [⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern10 (k : Nat) : ∃ xs : List Col, xs.length = 5*k+10 ∧
    LegalFrom zero xs ∧ cost xs = 15*k+34 :=
  build ⟨0,2,0,3,0⟩ ⟨3,0,0,0,0⟩ ⟨0,0,3,0,0⟩
    [⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩]
    [⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩]
    [⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩] (by decide) (by decide) (by decide) k

private theorem pattern11 (k : Nat) : ∃ xs : List Col, xs.length = 5*k+11 ∧
    LegalFrom zero xs ∧ cost xs = 15*k+37 :=
  build ⟨0,3,0,0,2⟩ ⟨0,0,0,3,0⟩ ⟨3,0,0,0,0⟩
    [⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩]
    [⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩]
    [⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,0,0⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩] (by decide) (by decide) (by decide) k

theorem attained (n : Nat) : ∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  by_cases h0 : n = 0
  · subst n
    exact ⟨[], rfl, by decide, rfl⟩
  by_cases h1 : n = 1
  · subst n
    exact ⟨[⟨0,0,3,0,3⟩], rfl, by decide, rfl⟩
  by_cases h2 : n = 2
  · subst n
    exact ⟨[⟨0,0,0,0,3⟩, ⟨0,3,3,0,0⟩], rfl, by decide, rfl⟩
  by_cases h3 : n = 3
  · subst n
    exact ⟨[⟨2,0,3,0,0⟩, ⟨0,0,0,0,2⟩, ⟨0,3,0,2,0⟩], rfl, by decide, rfl⟩
  by_cases h4 : n = 4
  · subst n
    exact ⟨[⟨3,0,0,2,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩], rfl, by decide, rfl⟩
  by_cases h5 : n = 5
  · subst n
    exact ⟨[⟨0,3,0,2,0⟩, ⟨0,0,0,0,2⟩, ⟨2,0,3,0,0⟩, ⟨0,0,0,0,2⟩, ⟨0,3,0,2,0⟩], rfl, by decide, rfl⟩
  by_cases h6 : n = 6
  · subst n
    exact ⟨[⟨0,3,0,0,2⟩, ⟨0,0,0,3,0⟩, ⟨3,0,0,0,0⟩, ⟨0,0,3,0,0⟩, ⟨0,0,0,0,3⟩, ⟨0,3,0,2,0⟩], rfl, by decide, rfl⟩
  let k := (n - 7) / 5
  have shape : n = 5*k+7 ∨ n = 5*k+8 ∨ n = 5*k+9 ∨ n = 5*k+10 ∨ n = 5*k+11 := by dsimp [k]; omega
  rcases shape with hs | hs | hs | hs | hs
  · obtain ⟨xs,hl,hv,hc⟩ := pattern7 k
    exact ⟨xs, hl.trans hs.symm, hv, by unfold value; split <;> (try split) <;> omega⟩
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
end CylinderFive
