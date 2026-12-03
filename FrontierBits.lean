import Init
/-! Soundness of packed frontier transitions. A natural number encodes a set
by its bits. A row digit is either a residual demand 0,1,2 or a supply 3,4. -/
namespace FrontierBits
abbrev D := Fin 5
abbrev Hit (x i : Nat) := x.testBit i = true
def band (n : Nat) := (1 <<< n) - 1
theorem band_hit {i n : Nat} (h : i < n) : Hit (band n) i := by
  simp [Hit, band, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, h]

def fan (x s : Nat) (p : D → Bool) : Nat :=
  (if p 0 then x else 0) ||| (if p 1 then x <<< s else 0) |||
  (if p 2 then x <<< (2*s) else 0) ||| (if p 3 then x <<< (3*s) else 0) |||
  (if p 4 then x <<< (4*s) else 0)

theorem fan_hit (d : D) (p : D → Bool) (hx : Hit x i) (hp : p d = true) :
    Hit (fan x s p) (i+s*d.val) := by
  have casesD : ∀ j : D, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  rcases casesD d with rfl | rfl | rfl | rfl | rfl <;>
    simp only [show (3 : D).val = 3 from rfl, show (4 : D).val = 4 from rfl, Nat.mul_comm s, fan,Hit,Nat.testBit_or,Bool.or_eq_true] <;>
    first
    | exact Or.inr (by simp [hp, Nat.testBit_shiftLeft, Hit] at *; assumption)
    | exact Or.inl (Or.inr (by simp [hp, Nat.testBit_shiftLeft, Hit] at *; assumption))
    | exact Or.inl (Or.inl (Or.inr (by simp [hp, Nat.testBit_shiftLeft, Hit] at *; assumption)))
    | exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [hp, Nat.testBit_shiftLeft, Hit] at *; assumption))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (by simpa [hp, Hit] using hx))))

def pattern (base : Nat) : List (Nat × (D → Bool)) → Nat
  | [] => base
  | (s,p)::ps => fan (pattern base ps) s p

def address : List (Nat × D) → Nat → Nat
  | [], q => q
  | (s,d)::ds, q => address ds q + s*d.val

inductive Fits : List (Nat × D) → List (Nat × (D → Bool)) → Prop where
  | nil : Fits [] []
  | cons (h : p d = true) (hs : Fits ds ps) : Fits ((s,d)::ds) ((s,p)::ps)

theorem pattern_hit (h : Fits ds ps) (hb : Hit base q) :
    Hit (pattern base ps) (address ds q) := by
  induction h with
  | nil => exact hb
  | cons h hs ih => exact fan_hit _ _ ih h

def move (x mask down up : Nat) := ((x &&& mask) >>> down) <<< up
theorem move_hit (hx : Hit x (i+down)) (hm : Hit mask (i+down)) :
    Hit (move x mask down up) (i+up) := by
  simp [move,Hit,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.add_comm down i, hx,hm] at *

def unite : List Nat → Nat
  | [] => 0
  | x::xs => x ||| unite xs
theorem unite_hit (hm : x ∈ xs) (h : Hit x i) : Hit (unite xs) i := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with rfl | hr
    · simpa [unite,Hit,Nat.testBit_or,h]
    · have hh := ih hr
      simp [unite,Hit,Nat.testBit_or,hh]

theorem disjoint_hit (h : x &&& y = 0) (hx : Hit x i) (hy : Hit y i) : False := by
  have he := congrArg (fun t : Nat => t.testBit i) h
  simp [hx,hy,Hit] at he


abbrev Label := Fin 4
def allD : List D := [0,1,2,3,4]
def allL : List Label := [0,1,2,3]
theorem memD : ∀ d : D, d ∈ allD := by decide
theorem memL : ∀ l : Label, l ∈ allL := by decide
def raw (d : D) (l : Label) : D := Fin.ofNat 5
  (if l.val ≥ 2 then l.val+1 else 2-l.val-(d.val-2))
def supply (l : Label) := l.val-1
def permits (d : D) (l : Label) : Bool := decide (d.val ≥ 3 ∨ d.val ≤ supply l)
def absorb (d n : D) : D := if d.val ≥ 3 then d else Fin.ofNat 5 (d.val-(n.val-2))
def tag (l : Label) : D := if l.val ≥ 2 then Fin.ofNat 5 (l.val+1) else 0
def digit (l left right prev : Label) := absorb (absorb (raw (tag prev) l) (tag left)) (tag right)
def strength (d : D) := d.val - 2
theorem digitStrength : ∀ l p q a : Label, strength (digit l p q a) = supply l := by decide
theorem tagStrength : ∀ l : Label, strength (tag l) = supply l := by decide
theorem rawCongr : ∀ d e : D, ∀ l : Label, strength d = strength e → raw d l = raw e l := by decide
theorem absorbCongr : ∀ d e f : D, strength e = strength f → absorb d e = absorb d f := by decide
theorem rawStrength : ∀ d : D, ∀ l : Label, strength (raw d l) = supply l := by decide
theorem absorbStrength : ∀ d e : D, strength (absorb d e) = strength d := by decide

def insertRow (x s : Nat) (M : D → Nat) := unite (allD.map fun d =>
  unite (allL.map fun l => if permits d l then
    move x (M d) (s*d.val) (s*(raw d l).val+l.val) else 0))
theorem insert_hit (h : Hit x (i+s*d.val)) (hm : Hit (M d) (i+s*d.val))
    (hp : permits d l = true) :
    Hit (insertRow x s M) (i+(s*(raw d l).val+l.val)) := by
  first | unfold insertRow | unfold edgeRow
  apply unite_hit (List.mem_map_of_mem (a := d) (memD d))
  apply unite_hit (List.mem_map_of_mem (a := l) (memL l))
  simpa [hp] using move_hit (up := s*(raw d l).val+l.val) h hm

def edgeRow (x s : Nat) (M N : D → Nat) := unite (allD.map fun d =>
  unite (allD.map fun e => move x (M d &&& N e) (s*d.val) (s*(absorb d e).val)))
theorem edge_hit (h : Hit x (i+s*d.val)) (hm : Hit (M d) (i+s*d.val))
    (hn : Hit (N e) (i+s*d.val)) :
    Hit (edgeRow x s M N) (i+s*(absorb d e).val) := by
  first | unfold insertRow | unfold edgeRow
  apply unite_hit (List.mem_map_of_mem (a := d) (memD d))
  apply unite_hit (List.mem_map_of_mem (a := e) (memD e))
  apply move_hit (mask := M d &&& N e) h
  simp [Hit,hm,hn]

def repeatFive (x s : Nat) := fan x s (fun _ => true)
def field (m j : Nat) (p : D → Bool) (base : Nat) := pattern base
  ((List.range m).map fun r => (64*5^r, if r=j then p else fun _ => true))
def mask (m j : Nat) (d : D) := field m j (fun e => e==d) (band 64)
def budget (m : Nat) (bits : Nat) := pattern bits
  ((List.range m).map fun r => (64*5^r, fun _ => true))
def terminal (m : Nat) (bits : Nat) := pattern bits
  ((List.range m).map fun r => (64*5^r, fun d => decide (d.val=0 ∨ 3≤d.val)))

def insertAll (m x : Nat) := (List.range m).foldl (fun v j =>
  insertRow v (64*5^j) (mask m j)) x
def edgeAll (m x : Nat) := (List.range m).foldl (fun v j =>
  edgeRow (edgeRow v (64*5^j) (mask m j) (mask m ((j+m-1)%m)))
    (64*5^j) (mask m j) (mask m ((j+1)%m))) x
def advance (m x : Nat) := edgeAll m (insertAll m x)

def smear (x : Nat) := [1,2,4,8,16].foldl (fun v j => v ||| (v <<< j)) x
theorem smear_hit (h : Hit x i) : Hit (smear x) i := by
  have keep (v j : Nat) (hv : Hit v i) : Hit (v ||| v <<< j) i := by simp [Hit,hv]
  exact keep _ _ (keep _ _ (keep _ _ (keep _ _ (keep _ _ h))))

def normalize (m cap delta x : Nat) :=
  budget m (1 <<< cap) |||
    (budget m (band (cap+1)) &&& smear ((x >>> delta) &&& budget m (band (cap+1))))
def seed (m cap k : Nat) := budget m (1 <<< cap) ||| ((band (cap+1-k)) <<< k)


def profiles (m cap k : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => seed m cap k
  | n+1 => normalize m cap (v (n+1)-v n) (advance m (profiles m cap k v n))

def Good (m cap k : Nat) (v : Nat → Nat) (n : Nat) :=
  let f := profiles m cap k v n
  (f &&& terminal m (band k) = 0) ∧
  (advance m f &&& budget m (band (v (n+1)-v n)) = 0)

instance (m cap k : Nat) (v : Nat → Nat) (n : Nat) : Decidable (Good m cap k v n) := by
  unfold Good
  infer_instance

theorem periodicGood (m cap k H p : Nat) (v : Nat → Nat) (hp : 0 < p)
    (cycle : profiles m cap k v (H+p) = profiles m cap k v H)
    (delta : ∀ n, H ≤ n → v (n+p+1)-v (n+p) = v (n+1)-v n)
    (initial : ∀ n : Fin (H+p), Good m cap k v n.val) : ∀ n, Good m cap k v n := by
  have recur (n : Nat) : H ≤ n → profiles m cap k v (n+p) = profiles m cap k v n := by
    intro h
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    induction a with
    | zero => simpa using cycle
    | succ a ih =>
      have hd := delta (H+a) (by omega)
      rw [show H+(a+1)+p = (H+a+p)+1 by omega]
      simp only [Nat.add_succ, profiles, hd, ih (by omega)] <;> rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < H+p
    · exact initial ⟨n,small⟩
    · let a := n-p
      have ha : H ≤ a := by dsimp [a]; omega
      have he : n = a+p := by dsimp [a]; omega
      have prev := ih a (by dsimp [a]; omega)
      rw [he]
      unfold Good at *
      rwa [recur a ha, delta a ha]

theorem address_add (ds : List (Nat × D)) (q : Nat) :
    address ds q = address ds 0 + q := by
  induction ds with
  | nil => simp [address]
  | cons sd ds ih => cases sd; simp only [address, ih]; omega

theorem norm_hit (x m cap delta off q : Nat) (hq : delta ≤ q)
    (hx : Hit x (off+q))
    (border : Hit (budget m (1 <<< cap)) (off+cap))
    (legal : ∀ z, z ≤ cap → Hit (budget m (band (cap+1))) (off+z)) :
    Hit (normalize m cap delta x) (off+min cap (q-delta)) := by
  by_cases h : cap ≤ q-delta
  · simp [normalize, Hit, Nat.min_eq_left h, border]
  · have hm := legal (q-delta) (by omega)
    have hs : Hit (x >>> delta) (off+(q-delta)) := by
      simpa only [Hit,Nat.testBit_shiftRight,show delta+(off+(q-delta))=off+q by omega] using hx
    have hc : Hit ((x >>> delta) &&& budget m (band (cap+1))) (off+(q-delta)) := by
      simp [Hit,Nat.testBit_and,hs,hm]
    have ht := smear_hit hc
    simp only [normalize, Nat.min_eq_right (by omega : q-delta ≤ cap), Hit,Nat.testBit_or,Nat.testBit_and,
      hm,ht,Bool.and_self,Bool.or_true]


end FrontierBits
