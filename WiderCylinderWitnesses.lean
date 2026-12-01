import Init

/-! Explicit four-valued double Roman labelings attaining the proposed values
for every length at circumferences 6, 7, 8 and 9. The theorems give upper bounds. -/
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

namespace Cylinder6Upper
abbrev Label := Fin 4
structure Col where
  a : Label
  b : Label
  c : Label
  d : Label
  e : Label
  f : Label
  deriving DecidableEq

def zero : Col := ⟨0,0,0,0,0,0⟩
def wt (a : Col) := a.a.val + a.b.val + a.c.val + a.d.val + a.e.val + a.f.val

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
  vertex b.a b.f b.b a.a c.a = true ∧
  vertex b.b b.a b.c a.b c.b = true ∧
  vertex b.c b.b b.d a.c c.c = true ∧
  vertex b.d b.c b.e a.d c.d = true ∧
  vertex b.e b.d b.f a.e c.e = true ∧
  vertex b.f b.e b.a a.f c.f = true

def first : List Col → Col
  | [] => zero
  | a :: _ => a

def LegalFrom (prev : Col) : List Col → Prop
  | [] => True
  | b :: rest => ok prev b (first rest) ∧ LegalFrom b rest

def cost : List Col → Nat
  | [] => 0
  | b :: rest => wt b + cost rest

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance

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


private def base : Nat → Nat
  | 0 => 0
  | 1 => 6
  | 2 => 11
  | 3 => 15
  | _ => 0

def value (n : Nat) := if n < 1 then base n else
  base (1 + (n-1) % 3) + 12 * ((n-1) / 3)

private def c000003 : Col := ⟨0,0,0,0,0,3⟩
private def c000030 : Col := ⟨0,0,0,0,3,0⟩
private def c000202 : Col := ⟨0,0,0,2,0,2⟩
private def c000203 : Col := ⟨0,0,0,2,0,3⟩
private def c000230 : Col := ⟨0,0,0,2,3,0⟩
private def c000232 : Col := ⟨0,0,0,2,3,2⟩
private def c000303 : Col := ⟨0,0,0,3,0,3⟩
private def c003000 : Col := ⟨0,0,3,0,0,0⟩
private def c003330 : Col := ⟨0,0,3,3,3,0⟩
private def c020030 : Col := ⟨0,2,0,0,3,0⟩
private def c030000 : Col := ⟨0,3,0,0,0,0⟩
private def c030020 : Col := ⟨0,3,0,0,2,0⟩
private def c030300 : Col := ⟨0,3,0,3,0,0⟩
private def c202000 : Col := ⟨2,0,2,0,0,0⟩
private def c300000 : Col := ⟨3,0,0,0,0,0⟩
private def c300030 : Col := ⟨3,0,0,0,3,0⟩
private def c300300 : Col := ⟨3,0,0,3,0,0⟩
private def c302000 : Col := ⟨3,0,2,0,0,0⟩
private def c303000 : Col := ⟨3,0,3,0,0,0⟩

private theorem ray4 (k : Nat) : ∃ xs : List Col, xs.length = 6*k+4 ∧
    LegalFrom zero xs ∧ cost xs = 24*k+18 :=
  build c000303 c000303 c030000
    [c030000]
    [c000030, c303000, c000030, c030000, c000303, c030000]
    [c000030, c303000] (by decide) (by decide) (by decide) k

private theorem ray5 (k : Nat) : ∃ xs : List Col, xs.length = 6*k+5 ∧
    LegalFrom zero xs ∧ cost xs = 24*k+23 :=
  build c030020 c000303 c030000
    [c000303, c030000]
    [c000030, c303000, c000030, c030000, c000303, c030000]
    [c000030, c303000] (by decide) (by decide) (by decide) k

private theorem ray6 (k : Nat) : ∃ xs : List Col, xs.length = 6*k+6 ∧
    LegalFrom zero xs ∧ cost xs = 24*k+27 :=
  build c300030 c300030 c003000
    [c003000]
    [c000003, c030300, c000003, c003000, c300030, c003000]
    [c000203, c030000, c000230, c302000] (by decide) (by decide) (by decide) k

private theorem ray7 (k : Nat) : ∃ xs : List Col, xs.length = 6*k+7 ∧
    LegalFrom zero xs ∧ cost xs = 24*k+30 :=
  build c303000 c303000 c000030
    [c000030]
    [c030000, c000303, c030000, c000030, c303000, c000030]
    [c030000, c000303, c030000, c000030, c303000] (by decide) (by decide) (by decide) k

private theorem ray8 (k : Nat) : ∃ xs : List Col, xs.length = 6*k+8 ∧
    LegalFrom zero xs ∧ cost xs = 24*k+35 :=
  build c020030 c303000 c000030
    [c303000, c000030]
    [c030000, c000303, c030000, c000030, c303000, c000030]
    [c030000, c000303, c030000, c000030, c303000] (by decide) (by decide) (by decide) k

private theorem ray9 (k : Nat) : ∃ xs : List Col, xs.length = 6*k+9 ∧
    LegalFrom zero xs ∧ cost xs = 24*k+39 :=
  build c030300 c030300 c000003
    [c000003]
    [c003000, c300030, c003000, c000003, c030300, c000003]
    [c003000, c300030, c003000, c000203, c030000, c000230, c302000] (by decide) (by decide) (by decide) k

private theorem periodicWord (r k : Nat) (hr : r < 6) : ∃ xs : List Col,
    xs.length = 6*k+4+r ∧ LegalFrom zero xs ∧ cost xs = value (6*k+4+r) := by
  match r with
  | 0 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray4 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 6*k+4+0
    change cost xs = value z
    have h₁ : ¬ z < 1 := by dsimp [z]; omega
    have h₂ : (z-1) % 3 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 6 + 12 * ((z-1) / 3)
    dsimp [z]; omega
  | 1 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray5 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 6*k+4+1
    change cost xs = value z
    have h₁ : ¬ z < 1 := by dsimp [z]; omega
    have h₂ : (z-1) % 3 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 11 + 12 * ((z-1) / 3)
    dsimp [z]; omega
  | 2 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray6 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 6*k+4+2
    change cost xs = value z
    have h₁ : ¬ z < 1 := by dsimp [z]; omega
    have h₂ : (z-1) % 3 = 2 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 15 + 12 * ((z-1) / 3)
    dsimp [z]; omega
  | 3 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray7 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 6*k+4+3
    change cost xs = value z
    have h₁ : ¬ z < 1 := by dsimp [z]; omega
    have h₂ : (z-1) % 3 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 6 + 12 * ((z-1) / 3)
    dsimp [z]; omega
  | 4 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray8 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 6*k+4+4
    change cost xs = value z
    have h₁ : ¬ z < 1 := by dsimp [z]; omega
    have h₂ : (z-1) % 3 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 11 + 12 * ((z-1) / 3)
    dsimp [z]; omega
  | 5 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray9 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 6*k+4+5
    change cost xs = value z
    have h₁ : ¬ z < 1 := by dsimp [z]; omega
    have h₂ : (z-1) % 3 = 2 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 15 + 12 * ((z-1) / 3)
    dsimp [z]; omega
  | j+6 => omega

theorem attained (n : Nat) : ∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  match n with
  | 0 => exact ⟨[], rfl, by decide, rfl⟩
  | 1 => exact ⟨[c300300], rfl, by decide, rfl⟩
  | 2 => exact ⟨[c020030, c303000], rfl, by decide, rfl⟩
  | 3 => exact ⟨[c300000, c003330, c300000], rfl, by decide, rfl⟩
  | j+4 =>
    have hh := periodicWord (j % 6) (j / 6) (Nat.mod_lt _ (by decide))
    have he : 6*(j / 6)+4+j%6 = j+4 := by omega
    rwa [he] at hh

#check attained
end Cylinder6Upper

namespace Cylinder7Upper
abbrev Label := Fin 4
structure Col where
  a : Label
  b : Label
  c : Label
  d : Label
  e : Label
  f : Label
  g : Label
  deriving DecidableEq

def zero : Col := ⟨0,0,0,0,0,0,0⟩
def wt (a : Col) := a.a.val + a.b.val + a.c.val + a.d.val + a.e.val + a.f.val + a.g.val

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
  vertex b.a b.g b.b a.a c.a = true ∧
  vertex b.b b.a b.c a.b c.b = true ∧
  vertex b.c b.b b.d a.c c.c = true ∧
  vertex b.d b.c b.e a.d c.d = true ∧
  vertex b.e b.d b.f a.e c.e = true ∧
  vertex b.f b.e b.g a.f c.f = true ∧
  vertex b.g b.f b.a a.g c.g = true

def first : List Col → Col
  | [] => zero
  | a :: _ => a

def LegalFrom (prev : Col) : List Col → Prop
  | [] => True
  | b :: rest => ok prev b (first rest) ∧ LegalFrom b rest

def cost : List Col → Nat
  | [] => 0
  | b :: rest => wt b + cost rest

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance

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


private def base : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 12
  | 3 => 18
  | 4 => 21
  | 5 => 27
  | 6 => 32
  | _ => 0

def value (n : Nat) := if n < 5 then base n else
  base (5 + (n-5) % 2) + 9 * ((n-5) / 2)

private def c0000003 : Col := ⟨0,0,0,0,0,0,3⟩
private def c0000030 : Col := ⟨0,0,0,0,0,3,0⟩
private def c0000033 : Col := ⟨0,0,0,0,0,3,3⟩
private def c0000300 : Col := ⟨0,0,0,0,3,0,0⟩
private def c0000303 : Col := ⟨0,0,0,0,3,0,3⟩
private def c0000330 : Col := ⟨0,0,0,0,3,3,0⟩
private def c0003000 : Col := ⟨0,0,0,3,0,0,0⟩
private def c0003003 : Col := ⟨0,0,0,3,0,0,3⟩
private def c0003030 : Col := ⟨0,0,0,3,0,3,0⟩
private def c0003300 : Col := ⟨0,0,0,3,3,0,0⟩
private def c0020030 : Col := ⟨0,0,2,0,0,3,0⟩
private def c0030000 : Col := ⟨0,0,3,0,0,0,0⟩
private def c0030003 : Col := ⟨0,0,3,0,0,0,3⟩
private def c0030030 : Col := ⟨0,0,3,0,0,3,0⟩
private def c0030300 : Col := ⟨0,0,3,0,3,0,0⟩
private def c0033000 : Col := ⟨0,0,3,3,0,0,0⟩
private def c0033330 : Col := ⟨0,0,3,3,3,3,0⟩
private def c0200020 : Col := ⟨0,2,0,0,0,2,0⟩
private def c0300000 : Col := ⟨0,3,0,0,0,0,0⟩
private def c0300003 : Col := ⟨0,3,0,0,0,0,3⟩
private def c0300030 : Col := ⟨0,3,0,0,0,3,0⟩
private def c0300300 : Col := ⟨0,3,0,0,3,0,0⟩
private def c0303000 : Col := ⟨0,3,0,3,0,0,0⟩
private def c0330000 : Col := ⟨0,3,3,0,0,0,0⟩
private def c3000000 : Col := ⟨3,0,0,0,0,0,0⟩
private def c3000003 : Col := ⟨3,0,0,0,0,0,3⟩
private def c3000030 : Col := ⟨3,0,0,0,0,3,0⟩
private def c3000300 : Col := ⟨3,0,0,0,3,0,0⟩
private def c3003000 : Col := ⟨3,0,0,3,0,0,0⟩
private def c3020200 : Col := ⟨3,0,2,0,2,0,0⟩
private def c3020300 : Col := ⟨3,0,2,0,3,0,0⟩
private def c3030000 : Col := ⟨3,0,3,0,0,0,0⟩
private def c3300000 : Col := ⟨3,3,0,0,0,0,0⟩

private theorem ray8 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+8 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+41 :=
  build c0300030 c0030300 c0000003
    [c0003000, c3000003, c0030300, c0000003]
    [c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003]
    [c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray9 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+9 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+45 :=
  build c0300300 c3000030 c0030000
    [c0000003, c0033000, c3000030, c0030000]
    [c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000]
    [c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray10 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+10 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+50 :=
  build c0030003 c0003030 c3000000
    [c0000300, c3300000, c0003030, c3000000]
    [c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000]
    [c0030300, c0000003, c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray11 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+11 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+54 :=
  build c0030030 c0300003 c0003000
    [c3000000, c0003300, c0300003, c0003000]
    [c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000]
    [c3000030, c0030000, c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray12 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+12 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+59 :=
  build c3003000 c0000303 c0300000
    [c0000030, c0330000, c0000303, c0300000]
    [c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000]
    [c0003030, c3000000, c0030300, c0000003, c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray13 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+13 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+63 :=
  build c0003003 c3030000 c0000300
    [c0300000, c0000330, c3030000, c0000300]
    [c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300]
    [c0300003, c0003000, c3000030, c0030000, c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray14 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+14 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+68 :=
  build c0300300 c3000030 c0030000
    [c0000003, c0033000, c3000030, c0030000]
    [c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000]
    [c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray15 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+15 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+72 :=
  build c3000300 c0303000 c0000030
    [c0030000, c0000033, c0303000, c0000030]
    [c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030]
    [c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray16 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+16 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+77 :=
  build c0030030 c0300003 c0003000
    [c3000000, c0003300, c0300003, c0003000]
    [c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000]
    [c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray17 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+17 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+81 :=
  build c0300030 c0030300 c0000003
    [c0003000, c3000003, c0030300, c0000003]
    [c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003]
    [c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray18 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+18 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+86 :=
  build c0003003 c3030000 c0000300
    [c0300000, c0000330, c3030000, c0000300]
    [c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300]
    [c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray19 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+19 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+90 :=
  build c0030003 c0003030 c3000000
    [c0000300, c3300000, c0003030, c3000000]
    [c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000]
    [c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray20 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+20 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+95 :=
  build c3000300 c0303000 c0000030
    [c0030000, c0000033, c0303000, c0000030]
    [c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0000030]
    [c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000, c0003030, c3000000, c0030300, c0000003, c0303000, c0020030, c3003000] (by decide) (by decide) (by decide) k

private theorem ray21 (k : Nat) : ∃ xs : List Col, xs.length = 14*k+21 ∧
    LegalFrom zero xs ∧ cost xs = 63*k+99 :=
  build c3003000 c0000303 c0300000
    [c0000030, c0330000, c0000303, c0300000]
    [c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0300000]
    [c0003030, c3000000, c0030300, c0000003, c0303000, c0000030, c3030000, c0000300, c0300003, c0003000, c3000030, c0030000, c0000303, c0330000, c0000030, c3003000] (by decide) (by decide) (by decide) k

private theorem periodicWord (r k : Nat) (hr : r < 14) : ∃ xs : List Col,
    xs.length = 14*k+8+r ∧ LegalFrom zero xs ∧ cost xs = value (14*k+8+r) := by
  match r with
  | 0 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray8 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+0
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 1 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray9 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+1
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 2 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray10 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+2
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 3 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray11 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+3
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 4 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray12 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+4
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 5 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray13 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+5
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 6 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray14 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+6
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 7 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray15 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+7
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 8 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray16 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+8
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 9 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray17 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+9
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 10 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray18 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+10
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 11 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray19 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+11
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 12 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray20 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+12
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 32 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | 13 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray21 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 14*k+8+13
    change cost xs = value z
    have h₁ : ¬ z < 5 := by dsimp [z]; omega
    have h₂ : (z-5) % 2 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 27 + 9 * ((z-5) / 2)
    dsimp [z]; omega
  | j+14 => omega

theorem attained (n : Nat) : ∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  match n with
  | 0 => exact ⟨[], rfl, by decide, rfl⟩
  | 1 => exact ⟨[c3020300], rfl, by decide, rfl⟩
  | 2 => exact ⟨[c0030030, c3003000], rfl, by decide, rfl⟩
  | 3 => exact ⟨[c3000000, c0033330, c3000000], rfl, by decide, rfl⟩
  | 4 => exact ⟨[c0003003, c0300000, c0000330, c3030000], rfl, by decide, rfl⟩
  | 5 => exact ⟨[c0300030, c0003003, c0300000, c0000330, c3030000], rfl, by decide, rfl⟩
  | 6 => exact ⟨[c3020200, c0200020, c0003003, c0300000, c0000330, c3030000], rfl, by decide, rfl⟩
  | 7 => exact ⟨[c3030000, c0000330, c0300000, c0003003, c0300000, c0000330, c3030000], rfl, by decide, rfl⟩
  | j+8 =>
    have hh := periodicWord (j % 14) (j / 14) (Nat.mod_lt _ (by decide))
    have he : 14*(j / 14)+8+j%14 = j+8 := by omega
    rwa [he] at hh

#check attained
end Cylinder7Upper

namespace Cylinder8Upper
abbrev Label := Fin 4
structure Col where
  a : Label
  b : Label
  c : Label
  d : Label
  e : Label
  f : Label
  g : Label
  h : Label
  deriving DecidableEq

def zero : Col := ⟨0,0,0,0,0,0,0,0⟩
def wt (a : Col) := a.a.val + a.b.val + a.c.val + a.d.val + a.e.val + a.f.val + a.g.val + a.h.val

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
  vertex b.a b.h b.b a.a c.a = true ∧
  vertex b.b b.a b.c a.b c.b = true ∧
  vertex b.c b.b b.d a.c c.c = true ∧
  vertex b.d b.c b.e a.d c.d = true ∧
  vertex b.e b.d b.f a.e c.e = true ∧
  vertex b.f b.e b.g a.f c.f = true ∧
  vertex b.g b.f b.h a.g c.g = true ∧
  vertex b.h b.g b.a a.h c.h = true

def first : List Col → Col
  | [] => zero
  | a :: _ => a

def LegalFrom (prev : Col) : List Col → Prop
  | [] => True
  | b :: rest => ok prev b (first rest) ∧ LegalFrom b rest

def cost : List Col → Nat
  | [] => 0
  | b :: rest => wt b + cost rest

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance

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


private def base : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 12
  | 3 => 18
  | 4 => 24
  | 5 => 29
  | 6 => 35
  | 7 => 40
  | 8 => 46
  | 9 => 51
  | 10 => 57
  | 11 => 62
  | 12 => 68
  | 13 => 73
  | 14 => 79
  | 15 => 84
  | 16 => 90
  | 17 => 95
  | 18 => 100
  | 19 => 106
  | 20 => 112
  | 21 => 117
  | _ => 0

def value (n : Nat) := if n < 12 then base n else
  base (12 + (n-12) % 10) + 54 * ((n-12) / 10)

private def c00000003 : Col := ⟨0,0,0,0,0,0,0,3⟩
private def c00000030 : Col := ⟨0,0,0,0,0,0,3,0⟩
private def c00000033 : Col := ⟨0,0,0,0,0,0,3,3⟩
private def c00000300 : Col := ⟨0,0,0,0,0,3,0,0⟩
private def c00000303 : Col := ⟨0,0,0,0,0,3,0,3⟩
private def c00000330 : Col := ⟨0,0,0,0,0,3,3,0⟩
private def c00003000 : Col := ⟨0,0,0,0,3,0,0,0⟩
private def c00003003 : Col := ⟨0,0,0,0,3,0,0,3⟩
private def c00003030 : Col := ⟨0,0,0,0,3,0,3,0⟩
private def c00003033 : Col := ⟨0,0,0,0,3,0,3,3⟩
private def c00003300 : Col := ⟨0,0,0,0,3,3,0,0⟩
private def c00003303 : Col := ⟨0,0,0,0,3,3,0,3⟩
private def c00003330 : Col := ⟨0,0,0,0,3,3,3,0⟩
private def c00030000 : Col := ⟨0,0,0,3,0,0,0,0⟩
private def c00030002 : Col := ⟨0,0,0,3,0,0,0,2⟩
private def c00030003 : Col := ⟨0,0,0,3,0,0,0,3⟩
private def c00030030 : Col := ⟨0,0,0,3,0,0,3,0⟩
private def c00030300 : Col := ⟨0,0,0,3,0,3,0,0⟩
private def c00030303 : Col := ⟨0,0,0,3,0,3,0,3⟩
private def c00030330 : Col := ⟨0,0,0,3,0,3,3,0⟩
private def c00033000 : Col := ⟨0,0,0,3,3,0,0,0⟩
private def c00033030 : Col := ⟨0,0,0,3,3,0,3,0⟩
private def c00200020 : Col := ⟨0,0,2,0,0,0,2,0⟩
private def c00200030 : Col := ⟨0,0,2,0,0,0,3,0⟩
private def c00300000 : Col := ⟨0,0,3,0,0,0,0,0⟩
private def c00300003 : Col := ⟨0,0,3,0,0,0,0,3⟩
private def c00300020 : Col := ⟨0,0,3,0,0,0,2,0⟩
private def c00300030 : Col := ⟨0,0,3,0,0,0,3,0⟩
private def c00300300 : Col := ⟨0,0,3,0,0,3,0,0⟩
private def c00303000 : Col := ⟨0,0,3,0,3,0,0,0⟩
private def c00303030 : Col := ⟨0,0,3,0,3,0,3,0⟩
private def c00303300 : Col := ⟨0,0,3,0,3,3,0,0⟩
private def c00330000 : Col := ⟨0,0,3,3,0,0,0,0⟩
private def c00330300 : Col := ⟨0,0,3,3,0,3,0,0⟩
private def c02000300 : Col := ⟨0,2,0,0,0,3,0,0⟩
private def c02003002 : Col := ⟨0,2,0,0,3,0,0,2⟩
private def c02020202 : Col := ⟨0,2,0,2,0,2,0,2⟩
private def c03000000 : Col := ⟨0,3,0,0,0,0,0,0⟩
private def c03000003 : Col := ⟨0,3,0,0,0,0,0,3⟩
private def c03000030 : Col := ⟨0,3,0,0,0,0,3,0⟩
private def c03000033 : Col := ⟨0,3,0,0,0,0,3,3⟩
private def c03000200 : Col := ⟨0,3,0,0,0,2,0,0⟩
private def c03000300 : Col := ⟨0,3,0,0,0,3,0,0⟩
private def c03002020 : Col := ⟨0,3,0,0,2,0,2,0⟩
private def c03003000 : Col := ⟨0,3,0,0,3,0,0,0⟩
private def c03030000 : Col := ⟨0,3,0,3,0,0,0,0⟩
private def c03030003 : Col := ⟨0,3,0,3,0,0,0,3⟩
private def c03033000 : Col := ⟨0,3,0,3,3,0,0,0⟩
private def c03300000 : Col := ⟨0,3,3,0,0,0,0,0⟩
private def c03300003 : Col := ⟨0,3,3,0,0,0,0,3⟩
private def c03303000 : Col := ⟨0,3,3,0,3,0,0,0⟩
private def c20002000 : Col := ⟨2,0,0,0,2,0,0,0⟩
private def c20003000 : Col := ⟨2,0,0,0,3,0,0,0⟩
private def c20202020 : Col := ⟨2,0,2,0,2,0,2,0⟩
private def c30000000 : Col := ⟨3,0,0,0,0,0,0,0⟩
private def c30000003 : Col := ⟨3,0,0,0,0,0,0,3⟩
private def c30000030 : Col := ⟨3,0,0,0,0,0,3,0⟩
private def c30000300 : Col := ⟨3,0,0,0,0,3,0,0⟩
private def c30000303 : Col := ⟨3,0,0,0,0,3,0,3⟩
private def c30000330 : Col := ⟨3,0,0,0,0,3,3,0⟩
private def c30002000 : Col := ⟨3,0,0,0,2,0,0,0⟩
private def c30003000 : Col := ⟨3,0,0,0,3,0,0,0⟩
private def c30003030 : Col := ⟨3,0,0,0,3,0,3,0⟩
private def c30020200 : Col := ⟨3,0,0,2,0,2,0,0⟩
private def c30030000 : Col := ⟨3,0,0,3,0,0,0,0⟩
private def c30300000 : Col := ⟨3,0,3,0,0,0,0,0⟩
private def c30300003 : Col := ⟨3,0,3,0,0,0,0,3⟩
private def c30300030 : Col := ⟨3,0,3,0,0,0,3,0⟩
private def c30303000 : Col := ⟨3,0,3,0,3,0,0,0⟩
private def c30330000 : Col := ⟨3,0,3,3,0,0,0,0⟩
private def c33000000 : Col := ⟨3,3,0,0,0,0,0,0⟩
private def c33000030 : Col := ⟨3,3,0,0,0,0,3,0⟩
private def c33030000 : Col := ⟨3,3,0,3,0,0,0,0⟩

private theorem ray12 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+12 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+68 :=
  build c30003000 c00030300 c03000003
    [c00300030, c20002000, c02020202, c20002000, c00300030, c30002000, c00030300, c03000003]
    [c00003000, c30300030, c00003000, c03000003, c00030300, c30000000, c00303030, c30000000, c00030300, c03000003]
    [c20003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray13 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+13 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+73 :=
  build c30003000 c03000003 c00030300
    [c00300030, c20003000, c03000003, c00030300]
    [c30000000, c00303030, c30000000, c00030300, c03000003, c00003000, c30300030, c00003000, c03000003, c00030300]
    [c30000000, c00303030, c30000000, c00030300, c03000003, c20003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray14 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+14 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+79 :=
  build c00300030 c03030000 c00000303
    [c30003000, c00200030, c03030000, c00000303]
    [c00300000, c30003030, c00300000, c00000303, c03030000, c00000030, c30303000, c00000030, c03030000, c00000303]
    [c00300000, c30003030, c00300000, c00000303, c03030000, c00200030, c30003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray17 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+17 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+95 :=
  build c30003000 c03000003 c00030300
    [c00300030, c20002000, c02020202, c20002000, c00300030, c20003000, c03000003, c00030300]
    [c30000000, c00303030, c30000000, c00030300, c03000003, c00003000, c30300030, c00003000, c03000003, c00030300]
    [c30000000, c00303030, c30000000, c00030300, c03000003, c20003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray18 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+18 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+100 :=
  build c30003000 c00030300 c03000003
    [c00300030, c30002000, c00030300, c03000003]
    [c00003000, c30300030, c00003000, c03000003, c00030300, c30000000, c00303030, c30000000, c00030300, c03000003]
    [c00003000, c30300030, c00003000, c03000003, c00030300, c30000000, c00303030, c30000000, c00030300, c03000003, c20003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray19 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+19 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+106 :=
  build c00300030 c00000303 c03030000
    [c30003000, c00300020, c00000303, c03030000]
    [c00000030, c30303000, c00000030, c03030000, c00000303, c00300000, c30003030, c00300000, c00000303, c03030000]
    [c00000030, c30303000, c00000030, c03030000, c00000303, c00300000, c30003030, c00300000, c00000303, c03030000, c00200030, c30003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray20 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+20 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+112 :=
  build c03000300 c00003030 c30300000
    [c00030003, c03000200, c00003030, c30300000]
    [c00000300, c03030003, c00000300, c30300000, c00003030, c03000000, c00030303, c03000000, c00003030, c30300000]
    [c00000300, c03030003, c00000300, c30300000, c00003030, c03000000, c00030303, c03000000, c00003030, c30300000, c02000300, c00030003, c03000000, c00003330, c30300000] (by decide) (by decide) (by decide) k

private theorem ray21 (k : Nat) : ∃ xs : List Col, xs.length = 10*k+21 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+117 :=
  build c30003000 c03000003 c00030300
    [c00300030, c20002000, c02020202, c20002000, c00300030, c20002000, c02020202, c20002000, c00300030, c20003000, c03000003, c00030300]
    [c30000000, c00303030, c30000000, c00030300, c03000003, c00003000, c30300030, c00003000, c03000003, c00030300]
    [c30000000, c00303030, c30000000, c00030300, c03000003, c20003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray15 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+15 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+84 :=
  build c00030003 c00300003 c00003000
    [c03000300, c00300003, c00003000]
    [c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00000030, c30330000, c00000300, c03000003, c00033000, c30000030, c00300000, c00003303, c03000000, c00030030, c30000000, c00303300, c00000003, c03030000, c00000330, c30300000, c00003000, c03000033, c00030000, c30000300, c00300000, c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000]
    [c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray16 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+16 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+90 :=
  build c00300030 c00300300 c00000003
    [c30003000, c00300300, c00000003]
    [c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03000000, c00030330, c30000000, c00303000, c00000033, c03030000, c00000300, c30300003, c00003000, c03000030, c00030000, c30000303, c00300000, c00003030, c33000000, c00030300, c00000003, c03303000, c00000030, c30030000, c00000300, c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003]
    [c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03300000, c00000330, c30030000] (by decide) (by decide) (by decide) k

private theorem ray25 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+25 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+138 :=
  build c03002020 c30000300 c00300000
    [c00030002, c30000300, c00300000]
    [c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000, c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00000030, c30330000, c00000300, c03000003, c00033000, c30000030, c00300000, c00003303, c03000000, c00030030, c30000000, c00303300, c00000003, c03030000, c00000330, c30300000, c00003000, c03000033, c00030000, c30000300, c00300000]
    [c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000, c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray26 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+26 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+144 :=
  build c30003000 c30030000 c00000300
    [c00300030, c30030000, c00000300]
    [c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003, c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03000000, c00030330, c30000000, c00303000, c00000033, c03030000, c00000300, c30300003, c00003000, c03000030, c00030000, c30000303, c00300000, c00003030, c33000000, c00030300, c00000003, c03303000, c00000030, c30030000, c00000300]
    [c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003, c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03300000, c00000330, c30030000] (by decide) (by decide) (by decide) k

private theorem ray35 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+35 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+192 :=
  build c00030003 c00030030 c30000000
    [c03000300, c00030030, c30000000]
    [c00303300, c00000003, c03030000, c00000330, c30300000, c00003000, c03000033, c00030000, c30000300, c00300000, c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000, c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00000030, c30330000, c00000300, c03000003, c00033000, c30000030, c00300000, c00003303, c03000000, c00030030, c30000000]
    [c00303300, c00000003, c03030000, c00000330, c30300000, c00003000, c03000033, c00030000, c30000300, c00300000, c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000, c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray36 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+36 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+198 :=
  build c00300030 c03000030 c00030000
    [c30003000, c03000030, c00030000]
    [c30000303, c00300000, c00003030, c33000000, c00030300, c00000003, c03303000, c00000030, c30030000, c00000300, c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003, c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03000000, c00030330, c30000000, c00303000, c00000033, c03030000, c00000300, c30300003, c00003000, c03000030, c00030000]
    [c30000303, c00300000, c00003030, c33000000, c00030300, c00000003, c03303000, c00000030, c30030000, c00000300, c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003, c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03300000, c00000330, c30030000] (by decide) (by decide) (by decide) k

private theorem ray45 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+45 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+246 :=
  build c03000300 c03003000 c00000030
    [c00030003, c03003000, c00000030]
    [c30330000, c00000300, c03000003, c00033000, c30000030, c00300000, c00003303, c03000000, c00030030, c30000000, c00303300, c00000003, c03030000, c00000330, c30300000, c00003000, c03000033, c00030000, c30000300, c00300000, c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000, c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00000030]
    [c30330000, c00000300, c03000003, c00033000, c30000030, c00300000, c00003303, c03000000, c00030030, c30000000, c00303300, c00000003, c03030000, c00000330, c30300000, c00003000, c03000033, c00030000, c30000300, c00300000, c00003033, c03000000, c00030300, c30000003, c00303000, c00000030, c33030000, c00000300, c00300003, c00003000, c33000030, c00030000, c00000303, c03300000, c00003030, c30000000, c00330300, c00000003, c03003000, c00300030, c30003000] (by decide) (by decide) (by decide) k

private theorem ray46 (k : Nat) : ∃ xs : List Col, xs.length = 40*k+46 ∧
    LegalFrom zero xs ∧ cost xs = 216*k+252 :=
  build c30003000 c00003003 c03000000
    [c00300030, c00003003, c03000000]
    [c00030330, c30000000, c00303000, c00000033, c03030000, c00000300, c30300003, c00003000, c03000030, c00030000, c30000303, c00300000, c00003030, c33000000, c00030300, c00000003, c03303000, c00000030, c30030000, c00000300, c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003, c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03000000]
    [c00030330, c30000000, c00303000, c00000033, c03030000, c00000300, c30300003, c00003000, c03000030, c00030000, c30000303, c00300000, c00003030, c33000000, c00030300, c00000003, c03303000, c00000030, c30030000, c00000300, c03300003, c00003000, c30000030, c00330000, c00000303, c03000000, c00033030, c30000000, c00300300, c00000003, c03033000, c00000030, c30300000, c00003300, c03000003, c00030000, c30000330, c00300000, c00003003, c03300000, c00000330, c30030000] (by decide) (by decide) (by decide) k

private theorem periodicWord (r k : Nat) (hr : r < 40) : ∃ xs : List Col,
    xs.length = 40*k+12+r ∧ LegalFrom zero xs ∧ cost xs = value (40*k+12+r) := by
  match r with
  | 0 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray12 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+0
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 68 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 1 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray13 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+1
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 73 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 2 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray14 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+2
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 2 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 79 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 3 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray15 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+3
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 3 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 84 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 4 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray16 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+4
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 4 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 90 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 5 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray17 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+5
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 5 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 95 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 6 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray18 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+6
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 6 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 100 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 7 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray19 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+7
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 7 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 106 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 8 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray20 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+8
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 8 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 112 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 9 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray21 (4*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+9
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 9 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 117 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 10 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray12 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+10
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 68 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 11 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray13 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+11
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 73 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 12 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray14 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+12
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 2 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 79 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 13 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray25 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+13
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 3 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 84 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 14 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray26 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+14
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 4 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 90 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 15 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray17 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+15
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 5 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 95 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 16 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray18 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+16
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 6 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 100 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 17 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray19 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+17
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 7 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 106 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 18 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray20 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+18
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 8 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 112 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 19 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray21 (4*k+1)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+19
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 9 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 117 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 20 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray12 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+20
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 68 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 21 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray13 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+21
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 73 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 22 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray14 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+22
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 2 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 79 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 23 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray35 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+23
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 3 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 84 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 24 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray36 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+24
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 4 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 90 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 25 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray17 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+25
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 5 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 95 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 26 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray18 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+26
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 6 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 100 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 27 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray19 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+27
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 7 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 106 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 28 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray20 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+28
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 8 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 112 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 29 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray21 (4*k+2)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+29
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 9 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 117 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 30 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray12 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+30
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 68 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 31 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray13 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+31
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 1 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 73 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 32 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray14 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+32
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 2 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 79 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 33 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray45 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+33
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 3 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 84 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 34 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray46 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+34
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 4 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 90 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 35 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray17 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+35
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 5 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 95 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 36 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray18 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+36
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 6 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 100 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 37 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray19 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+37
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 7 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 106 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 38 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray20 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+38
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 8 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 112 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | 39 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray21 (4*k+3)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 40*k+12+39
    change cost xs = value z
    have h₁ : ¬ z < 12 := by dsimp [z]; omega
    have h₂ : (z-12) % 10 = 9 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 117 + 54 * ((z-12) / 10)
    dsimp [z]; omega
  | j+40 => omega

theorem attained (n : Nat) : ∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  match n with
  | 0 => exact ⟨[], rfl, by decide, rfl⟩
  | 1 => exact ⟨[c20202020], rfl, by decide, rfl⟩
  | 2 => exact ⟨[c00300030, c30003000], rfl, by decide, rfl⟩
  | 3 => exact ⟨[c30003000, c00300030, c30003000], rfl, by decide, rfl⟩
  | 4 => exact ⟨[c00003003, c03300000, c00000330, c30030000], rfl, by decide, rfl⟩
  | 5 => exact ⟨[c30020200, c00200020, c02003002, c00200020, c30020200], rfl, by decide, rfl⟩
  | 6 => exact ⟨[c30020200, c00200020, c02003002, c20003000, c00300030, c30003000], rfl, by decide, rfl⟩
  | 7 => exact ⟨[c30003000, c00300030, c20002000, c02020202, c20002000, c00300030, c30003000], rfl, by decide, rfl⟩
  | 8 => exact ⟨[c30003000, c00300030, c20002000, c02020202, c00200020, c30003000, c00300030, c30003000], rfl, by decide, rfl⟩
  | 9 => exact ⟨[c30020200, c00200020, c02003002, c00200020, c30020200, c00200020, c02003002, c00200020, c30020200], rfl, by decide, rfl⟩
  | 10 => exact ⟨[c30020200, c00200020, c02003002, c00200020, c30020200, c00200020, c02003002, c20003000, c00300030, c30003000], rfl, by decide, rfl⟩
  | 11 => exact ⟨[c30003000, c00300030, c20002000, c02020202, c20002000, c00300030, c20002000, c02020202, c20002000, c00300030, c30003000], rfl, by decide, rfl⟩
  | j+12 =>
    have hh := periodicWord (j % 40) (j / 40) (Nat.mod_lt _ (by decide))
    have he : 40*(j / 40)+12+j%40 = j+12 := by omega
    rwa [he] at hh

#check attained
end Cylinder8Upper

namespace Cylinder9Upper
abbrev Label := Fin 4
structure Col where
  a : Label
  b : Label
  c : Label
  d : Label
  e : Label
  f : Label
  g : Label
  h : Label
  i : Label
  deriving DecidableEq

def zero : Col := ⟨0,0,0,0,0,0,0,0,0⟩
def wt (a : Col) := a.a.val + a.b.val + a.c.val + a.d.val + a.e.val + a.f.val + a.g.val + a.h.val + a.i.val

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
  vertex b.a b.i b.b a.a c.a = true ∧
  vertex b.b b.a b.c a.b c.b = true ∧
  vertex b.c b.b b.d a.c c.c = true ∧
  vertex b.d b.c b.e a.d c.d = true ∧
  vertex b.e b.d b.f a.e c.e = true ∧
  vertex b.f b.e b.g a.f c.f = true ∧
  vertex b.g b.f b.h a.g c.g = true ∧
  vertex b.h b.g b.i a.h c.h = true ∧
  vertex b.i b.h b.a a.i c.i = true

def first : List Col → Col
  | [] => zero
  | a :: _ => a

def LegalFrom (prev : Col) : List Col → Prop
  | [] => True
  | b :: rest => ok prev b (first rest) ∧ LegalFrom b rest

def cost : List Col → Nat
  | [] => 0
  | b :: rest => wt b + cost rest

private instance (a b c : Col) : Decidable (ok a b c) := by unfold ok; infer_instance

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


private def base : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 15
  | 3 => 21
  | 4 => 28
  | _ => 0

def value (n : Nat) := if n < 4 then base n else
  base (4 + (n-4) % 1) + 6 * ((n-4) / 1)

private def c000030003 : Col := ⟨0,0,0,0,3,0,0,0,3⟩
private def c000200003 : Col := ⟨0,0,0,2,0,0,0,0,3⟩
private def c000200030 : Col := ⟨0,0,0,2,0,0,0,3,0⟩
private def c000202003 : Col := ⟨0,0,0,2,0,2,0,0,3⟩
private def c000300003 : Col := ⟨0,0,0,3,0,0,0,0,3⟩
private def c000300030 : Col := ⟨0,0,0,3,0,0,0,3,0⟩
private def c000300203 : Col := ⟨0,0,0,3,0,0,2,0,3⟩
private def c002030003 : Col := ⟨0,0,2,0,3,0,0,0,3⟩
private def c003000030 : Col := ⟨0,0,3,0,0,0,0,3,0⟩
private def c003000200 : Col := ⟨0,0,3,0,0,0,2,0,0⟩
private def c003000300 : Col := ⟨0,0,3,0,0,0,3,0,0⟩
private def c003000330 : Col := ⟨0,0,3,0,0,0,3,3,0⟩
private def c003002030 : Col := ⟨0,0,3,0,0,2,0,3,0⟩
private def c020300030 : Col := ⟨0,2,0,3,0,0,0,3,0⟩
private def c030000300 : Col := ⟨0,3,0,0,0,0,3,0,0⟩
private def c030003000 : Col := ⟨0,3,0,0,0,3,0,0,0⟩
private def c030003002 : Col := ⟨0,3,0,0,0,3,0,0,2⟩
private def c030020000 : Col := ⟨0,3,0,0,2,0,0,0,0⟩
private def c030020300 : Col := ⟨0,3,0,0,2,0,3,0,0⟩
private def c030023000 : Col := ⟨0,3,0,0,2,3,0,0,0⟩
private def c203000300 : Col := ⟨2,0,3,0,0,0,3,0,0⟩
private def c300003000 : Col := ⟨3,0,0,0,0,3,0,0,0⟩
private def c300030000 : Col := ⟨3,0,0,0,3,0,0,0,0⟩
private def c300030020 : Col := ⟨3,0,0,0,3,0,0,2,0⟩
private def c300203000 : Col := ⟨3,0,0,2,0,3,0,0,0⟩
private def c300300300 : Col := ⟨3,0,0,3,0,0,3,0,0⟩
private def c302003000 : Col := ⟨3,0,2,0,0,3,0,0,0⟩

private theorem ray7 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+7 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+46 :=
  build c003002030 c300030000 c003000300
    [c300030000, c003000300]
    [c000030003, c030000300, c000300003, c030003000, c000300030, c300003000, c003000030, c300030000, c003000300]
    [c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray8 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+8 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+52 :=
  build c300203000 c003000030 c300030000
    [c003000030, c300030000]
    [c003000300, c000030003, c030000300, c000300003, c030003000, c000300030, c300003000, c003000030, c300030000]
    [c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray9 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+9 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+58 :=
  build c020300030 c300003000 c003000030
    [c300003000, c003000030]
    [c300030000, c003000300, c000030003, c030000300, c000300003, c030003000, c000300030, c300003000, c003000030]
    [c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray10 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+10 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+64 :=
  build c030003002 c000300030 c300003000
    [c000300030, c300003000]
    [c003000030, c300030000, c003000300, c000030003, c030000300, c000300003, c030003000, c000300030, c300003000]
    [c003000030, c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray11 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+11 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+70 :=
  build c000300203 c030003000 c000300030
    [c030003000, c000300030]
    [c300003000, c003000030, c300030000, c003000300, c000030003, c030000300, c000300003, c030003000, c000300030]
    [c300003000, c003000030, c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray12 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+12 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+76 :=
  build c030020300 c000300003 c030003000
    [c000300003, c030003000]
    [c000300030, c300003000, c003000030, c300030000, c003000300, c000030003, c030000300, c000300003, c030003000]
    [c000300030, c300003000, c003000030, c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray13 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+13 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+82 :=
  build c002030003 c030000300 c000300003
    [c030000300, c000300003]
    [c030003000, c000300030, c300003000, c003000030, c300030000, c003000300, c000030003, c030000300, c000300003]
    [c030003000, c000300030, c300003000, c003000030, c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray14 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+14 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+88 :=
  build c203000300 c000030003 c030000300
    [c000030003, c030000300]
    [c000300003, c030003000, c000300030, c300003000, c003000030, c300030000, c003000300, c000030003, c030000300]
    [c000300003, c030003000, c000300030, c300003000, c003000030, c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem ray15 (k : Nat) : ∃ xs : List Col, xs.length = 9*k+15 ∧
    LegalFrom zero xs ∧ cost xs = 54*k+94 :=
  build c300030020 c003000300 c000030003
    [c003000300, c000030003]
    [c030000300, c000300003, c030003000, c000300030, c300003000, c003000030, c300030000, c003000300, c000030003]
    [c030000300, c000300003, c030003000, c000300030, c300003000, c003000030, c300030000, c003000300, c000200003, c030023000, c000200030, c302003000] (by decide) (by decide) (by decide) k

private theorem periodicWord (r k : Nat) (hr : r < 9) : ∃ xs : List Col,
    xs.length = 9*k+7+r ∧ LegalFrom zero xs ∧ cost xs = value (9*k+7+r) := by
  match r with
  | 0 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray7 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+0
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 1 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray8 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+1
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 2 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray9 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+2
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 3 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray10 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+3
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 4 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray11 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+4
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 5 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray12 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+5
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 6 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray13 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+6
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 7 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray14 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+7
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | 8 =>
    obtain ⟨xs,hl,hv,hc⟩ := ray15 (1*k+0)
    refine ⟨xs, by omega, hv, ?_⟩
    let z := 9*k+7+8
    change cost xs = value z
    have h₁ : ¬ z < 4 := by dsimp [z]; omega
    have h₂ : (z-4) % 1 = 0 := by dsimp [z]; omega
    rw [value, if_neg h₁, h₂]
    change cost xs = 28 + 6 * ((z-4) / 1)
    dsimp [z]; omega
  | j+9 => omega

theorem attained (n : Nat) : ∃ xs : List Col, xs.length = n ∧ LegalFrom zero xs ∧ cost xs = value n := by
  match n with
  | 0 => exact ⟨[], rfl, by decide, rfl⟩
  | 1 => exact ⟨[c300300300], rfl, by decide, rfl⟩
  | 2 => exact ⟨[c003000330, c300030000], rfl, by decide, rfl⟩
  | 3 => exact ⟨[c300030000, c003000330, c300030000], rfl, by decide, rfl⟩
  | 4 => exact ⟨[c000300203, c030003000, c000300030, c302003000], rfl, by decide, rfl⟩
  | 5 => exact ⟨[c030020300, c000300003, c030003000, c000300030, c302003000], rfl, by decide, rfl⟩
  | 6 => exact ⟨[c300030020, c003000200, c000202003, c030020000, c003000330, c300030000], rfl, by decide, rfl⟩
  | j+7 =>
    have hh := periodicWord (j % 9) (j / 9) (Nat.mod_lt _ (by decide))
    have he : 9*(j / 9)+7+j%9 = j+7 := by omega
    rwa [he] at hh

#check attained
end Cylinder9Upper
