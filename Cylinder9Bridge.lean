import FrontierBits
import WiderCylinderWitnesses

/-! Lower bound for every legal four-valued labeling, using the same
columns and cylindrical adjacency as the constructive upper bound. -/
open FrontierBits Cylinder9Upper
namespace Cylinder9Bridge
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem castHit {X a b : Nat} (eq : a=b) (h : Hit X a) : Hit X b := eq ▸ h

private def ix (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) := address [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)] q
private theorem mask0 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 0 d0) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun e : D => e == d0) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask1 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 1 d1) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d1) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask2 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 2 d2) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d2) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask3 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 3 d3) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d3) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask4 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 4 d4) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d4) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask5 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 5 d5) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d5) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask6 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 6 d6) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d6) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask7 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 7 d7) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d7) (by simp)
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem mask8 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hq : q < 64) :
    Hit (mask 9 8 d8) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ (band_hit hq)
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun e : D => e == d8) (by simp)
  exact Fits.nil
private theorem budgetHit (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q bits : Nat) (hb : Hit bits q) :
    Hit (budget 9 bits) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ hb
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  apply Fits.cons (p := fun _ : D => true) rfl
  exact Fits.nil
private theorem terminalHit (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q : Nat) (hb : Hit (band 12) q)
    (h0 : permits d0 0 = true)
    (h1 : permits d1 0 = true)
    (h2 : permits d2 0 = true)
    (h3 : permits d3 0 = true)
    (h4 : permits d4 0 = true)
    (h5 : permits d5 0 = true)
    (h6 : permits d6 0 = true)
    (h7 : permits d7 0 = true)
    (h8 : permits d8 0 = true) :
    Hit (terminal 9 (band 12)) (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  have accept : ∀ d : D, permits d 0 = true → decide (d.val=0 ∨ 3≤d.val) = true := by decide
  apply pattern_hit (ds := [(64, d0), (320, d1), (1600, d2), (8000, d3), (40000, d4), (200000, d5), (1000000, d6), (5000000, d7), (25000000, d8)]) (q := q) _ hb
  apply Fits.cons (accept _ h0)
  apply Fits.cons (accept _ h1)
  apply Fits.cons (accept _ h2)
  apply Fits.cons (accept _ h3)
  apply Fits.cons (accept _ h4)
  apply Fits.cons (accept _ h5)
  apply Fits.cons (accept _ h6)
  apply Fits.cons (accept _ h7)
  apply Fits.cons (accept _ h8)
  exact Fits.nil

private theorem insert0 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d0 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 64 (mask 9 0)) (ix (raw d0 l) d1 d2 d3 d4 d5 d6 d7 d8 (q+l.val)) := by
  let a := ix 0 d1 d2 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 64*d0.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix (raw d0 l) d1 d2 d3 d4 d5 d6 d7 d8 (q+l.val) = a + (64*(raw d0 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask0 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev0 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 64 (mask 9 0) (mask 9 8)) (ix (absorb d0 d8) d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  let a := ix 0 d1 d2 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 64*d0.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix (absorb d0 d8) d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + (64*(absorb d0 d8).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask0 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask8 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next0 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 64 (mask 9 0) (mask 9 1)) (ix (absorb d0 d1) d1 d2 d3 d4 d5 d6 d7 d8 (q)) := by
  let a := ix 0 d1 d2 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 64*d0.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix (absorb d0 d1) d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + (64*(absorb d0 d1).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask0 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask1 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert1 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d1 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 320 (mask 9 1)) (ix d0 (raw d1 l) d2 d3 d4 d5 d6 d7 d8 (q+l.val)) := by
  let a := ix d0 0 d2 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 320*d1.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 (raw d1 l) d2 d3 d4 d5 d6 d7 d8 (q+l.val) = a + (320*(raw d1 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask1 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev1 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 320 (mask 9 1) (mask 9 0)) (ix d0 (absorb d1 d0) d2 d3 d4 d5 d6 d7 d8 (q)) := by
  let a := ix d0 0 d2 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 320*d1.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 (absorb d1 d0) d2 d3 d4 d5 d6 d7 d8 (q) = a + (320*(absorb d1 d0).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask1 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask0 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next1 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 320 (mask 9 1) (mask 9 2)) (ix d0 (absorb d1 d2) d2 d3 d4 d5 d6 d7 d8 (q)) := by
  let a := ix d0 0 d2 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 320*d1.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 (absorb d1 d2) d2 d3 d4 d5 d6 d7 d8 (q) = a + (320*(absorb d1 d2).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask1 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask2 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert2 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d2 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 1600 (mask 9 2)) (ix d0 d1 (raw d2 l) d3 d4 d5 d6 d7 d8 (q+l.val)) := by
  let a := ix d0 d1 0 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 1600*d2.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 (raw d2 l) d3 d4 d5 d6 d7 d8 (q+l.val) = a + (1600*(raw d2 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask2 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev2 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 1600 (mask 9 2) (mask 9 1)) (ix d0 d1 (absorb d2 d1) d3 d4 d5 d6 d7 d8 (q)) := by
  let a := ix d0 d1 0 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 1600*d2.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 (absorb d2 d1) d3 d4 d5 d6 d7 d8 (q) = a + (1600*(absorb d2 d1).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask2 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask1 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next2 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 1600 (mask 9 2) (mask 9 3)) (ix d0 d1 (absorb d2 d3) d3 d4 d5 d6 d7 d8 (q)) := by
  let a := ix d0 d1 0 d3 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 1600*d2.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 (absorb d2 d3) d3 d4 d5 d6 d7 d8 (q) = a + (1600*(absorb d2 d3).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask2 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask3 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert3 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d3 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 8000 (mask 9 3)) (ix d0 d1 d2 (raw d3 l) d4 d5 d6 d7 d8 (q+l.val)) := by
  let a := ix d0 d1 d2 0 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 8000*d3.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 (raw d3 l) d4 d5 d6 d7 d8 (q+l.val) = a + (8000*(raw d3 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask3 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev3 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 8000 (mask 9 3) (mask 9 2)) (ix d0 d1 d2 (absorb d3 d2) d4 d5 d6 d7 d8 (q)) := by
  let a := ix d0 d1 d2 0 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 8000*d3.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 (absorb d3 d2) d4 d5 d6 d7 d8 (q) = a + (8000*(absorb d3 d2).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask3 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask2 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next3 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 8000 (mask 9 3) (mask 9 4)) (ix d0 d1 d2 (absorb d3 d4) d4 d5 d6 d7 d8 (q)) := by
  let a := ix d0 d1 d2 0 d4 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 8000*d3.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 (absorb d3 d4) d4 d5 d6 d7 d8 (q) = a + (8000*(absorb d3 d4).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask3 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask4 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert4 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d4 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 40000 (mask 9 4)) (ix d0 d1 d2 d3 (raw d4 l) d5 d6 d7 d8 (q+l.val)) := by
  let a := ix d0 d1 d2 d3 0 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 40000*d4.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 (raw d4 l) d5 d6 d7 d8 (q+l.val) = a + (40000*(raw d4 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask4 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev4 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 40000 (mask 9 4) (mask 9 3)) (ix d0 d1 d2 d3 (absorb d4 d3) d5 d6 d7 d8 (q)) := by
  let a := ix d0 d1 d2 d3 0 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 40000*d4.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 (absorb d4 d3) d5 d6 d7 d8 (q) = a + (40000*(absorb d4 d3).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask4 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask3 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next4 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 40000 (mask 9 4) (mask 9 5)) (ix d0 d1 d2 d3 (absorb d4 d5) d5 d6 d7 d8 (q)) := by
  let a := ix d0 d1 d2 d3 0 d5 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 40000*d4.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 (absorb d4 d5) d5 d6 d7 d8 (q) = a + (40000*(absorb d4 d5).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask4 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask5 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert5 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d5 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 200000 (mask 9 5)) (ix d0 d1 d2 d3 d4 (raw d5 l) d6 d7 d8 (q+l.val)) := by
  let a := ix d0 d1 d2 d3 d4 0 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 200000*d5.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 (raw d5 l) d6 d7 d8 (q+l.val) = a + (200000*(raw d5 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask5 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev5 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 200000 (mask 9 5) (mask 9 4)) (ix d0 d1 d2 d3 d4 (absorb d5 d4) d6 d7 d8 (q)) := by
  let a := ix d0 d1 d2 d3 d4 0 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 200000*d5.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 (absorb d5 d4) d6 d7 d8 (q) = a + (200000*(absorb d5 d4).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask5 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask4 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next5 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 200000 (mask 9 5) (mask 9 6)) (ix d0 d1 d2 d3 d4 (absorb d5 d6) d6 d7 d8 (q)) := by
  let a := ix d0 d1 d2 d3 d4 0 d6 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 200000*d5.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 (absorb d5 d6) d6 d7 d8 (q) = a + (200000*(absorb d5 d6).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask5 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask6 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert6 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d6 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 1000000 (mask 9 6)) (ix d0 d1 d2 d3 d4 d5 (raw d6 l) d7 d8 (q+l.val)) := by
  let a := ix d0 d1 d2 d3 d4 d5 0 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 1000000*d6.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 (raw d6 l) d7 d8 (q+l.val) = a + (1000000*(raw d6 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask6 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev6 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 1000000 (mask 9 6) (mask 9 5)) (ix d0 d1 d2 d3 d4 d5 (absorb d6 d5) d7 d8 (q)) := by
  let a := ix d0 d1 d2 d3 d4 d5 0 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 1000000*d6.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 (absorb d6 d5) d7 d8 (q) = a + (1000000*(absorb d6 d5).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask6 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask5 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next6 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 1000000 (mask 9 6) (mask 9 7)) (ix d0 d1 d2 d3 d4 d5 (absorb d6 d7) d7 d8 (q)) := by
  let a := ix d0 d1 d2 d3 d4 d5 0 d7 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 1000000*d6.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 (absorb d6 d7) d7 d8 (q) = a + (1000000*(absorb d6 d7).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask6 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask7 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert7 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d7 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 5000000 (mask 9 7)) (ix d0 d1 d2 d3 d4 d5 d6 (raw d7 l) d8 (q+l.val)) := by
  let a := ix d0 d1 d2 d3 d4 d5 d6 0 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 5000000*d7.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 d6 (raw d7 l) d8 (q+l.val) = a + (5000000*(raw d7 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask7 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev7 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 5000000 (mask 9 7) (mask 9 6)) (ix d0 d1 d2 d3 d4 d5 d6 (absorb d7 d6) d8 (q)) := by
  let a := ix d0 d1 d2 d3 d4 d5 d6 0 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 5000000*d7.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 d6 (absorb d7 d6) d8 (q) = a + (5000000*(absorb d7 d6).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask7 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask6 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next7 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 5000000 (mask 9 7) (mask 9 8)) (ix d0 d1 d2 d3 d4 d5 d6 (absorb d7 d8) d8 (q)) := by
  let a := ix d0 d1 d2 d3 d4 d5 d6 0 d8 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 5000000*d7.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 d6 (absorb d7 d8) d8 (q) = a + (5000000*(absorb d7 d8).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask7 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask8 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem insert8 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (l : Fin 4) (hp : permits d8 l = true) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (insertRow X 25000000 (mask 9 8)) (ix d0 d1 d2 d3 d4 d5 d6 d7 (raw d8 l) (q+l.val)) := by
  let a := ix d0 d1 d2 d3 d4 d5 d6 d7 0 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 25000000*d8.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 d6 d7 (raw d8 l) (q+l.val) = a + (25000000*(raw d8 l).val+l.val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask8 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (insert_hit (castHit eq₁ hx) (castHit eq₁ hm) hp)
private theorem prev8 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 25000000 (mask 9 8) (mask 9 7)) (ix d0 d1 d2 d3 d4 d5 d6 d7 (absorb d8 d7) (q)) := by
  let a := ix d0 d1 d2 d3 d4 d5 d6 d7 0 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 25000000*d8.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 d6 d7 (absorb d8 d7) (q) = a + (25000000*(absorb d8 d7).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask8 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask7 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem next8 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : D) (q X : Nat) (hq : q < 64)
    (hx : Hit X (ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q))) :
    Hit (edgeRow X 25000000 (mask 9 8) (mask 9 0)) (ix d0 d1 d2 d3 d4 d5 d6 d7 (absorb d8 d0) (q)) := by
  let a := ix d0 d1 d2 d3 d4 d5 d6 d7 0 (q)
  have eq₁ : ix d0 d1 d2 d3 d4 d5 d6 d7 d8 (q) = a + 25000000*d8.val := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have eq₂ : ix d0 d1 d2 d3 d4 d5 d6 d7 (absorb d8 d0) (q) = a + (25000000*(absorb d8 d0).val) := by simp only [a, ix, address, Fin.val_zero, Nat.mul_zero, Nat.add_zero] <;> ac_rfl
  have hm := mask8 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  have hn := mask0 d0 d1 d2 d3 d4 d5 d6 d7 d8 q hq
  exact castHit eq₂.symm (edge_hit (castHit eq₁ hx) (castHit eq₁ hm) (castHit eq₁ hn))
private theorem vertexOK : ∀ v l r a b : Fin 4,
    vertex v l r a b = true → permits (digit v l r b) a = true := by decide
private def st0 : List Col → D
  | [] => 0
  | b::xs => digit b.a b.i b.b (first xs).a
private theorem str0 (xs : List Col) : strength (st0 xs) = supply (first xs).a := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st1 : List Col → D
  | [] => 0
  | b::xs => digit b.b b.a b.c (first xs).b
private theorem str1 (xs : List Col) : strength (st1 xs) = supply (first xs).b := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st2 : List Col → D
  | [] => 0
  | b::xs => digit b.c b.b b.d (first xs).c
private theorem str2 (xs : List Col) : strength (st2 xs) = supply (first xs).c := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st3 : List Col → D
  | [] => 0
  | b::xs => digit b.d b.c b.e (first xs).d
private theorem str3 (xs : List Col) : strength (st3 xs) = supply (first xs).d := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st4 : List Col → D
  | [] => 0
  | b::xs => digit b.e b.d b.f (first xs).e
private theorem str4 (xs : List Col) : strength (st4 xs) = supply (first xs).e := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st5 : List Col → D
  | [] => 0
  | b::xs => digit b.f b.e b.g (first xs).f
private theorem str5 (xs : List Col) : strength (st5 xs) = supply (first xs).f := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st6 : List Col → D
  | [] => 0
  | b::xs => digit b.g b.f b.h (first xs).g
private theorem str6 (xs : List Col) : strength (st6 xs) = supply (first xs).g := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st7 : List Col → D
  | [] => 0
  | b::xs => digit b.h b.g b.i (first xs).h
private theorem str7 (xs : List Col) : strength (st7 xs) = supply (first xs).h := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _
private def st8 : List Col → D
  | [] => 0
  | b::xs => digit b.i b.h b.a (first xs).i
private theorem str8 (xs : List Col) : strength (st8 xs) = supply (first xs).i := by
  cases xs with
  | nil => rfl
  | cons b xs => exact digitStrength _ _ _ _

private theorem rowStep0 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (st0 xs) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q)))
    (hp0 : permits (st0 xs) b.a = true) :
    Hit (insertRow X 64 (mask 9 0)) (ix (raw (tag (first xs).a) b.a) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h0 := insert0 (st0 xs) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) b.a hp0 (q) X (by omega) hw
  rw [rawCongr _ (tag (first xs).a) _ ((str0 xs).trans (tagStrength _).symm)] at h0
  exact h0

private theorem rowStep1 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val)))
    (hp1 : permits (st1 xs) b.b = true) :
    Hit (insertRow X 320 (mask 9 1)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h1 := insert1 (raw (tag (first xs).a) b.a) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) b.b hp1 (q+b.a.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).b) _ ((str1 xs).trans (tagStrength _).symm)] at h1
  exact h1

private theorem rowStep2 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val)))
    (hp2 : permits (st2 xs) b.c = true) :
    Hit (insertRow X 1600 (mask 9 2)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h2 := insert2 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) b.c hp2 (q+b.a.val+b.b.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).c) _ ((str2 xs).trans (tagStrength _).symm)] at h2
  exact h2

private theorem rowStep3 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val)))
    (hp3 : permits (st3 xs) b.d = true) :
    Hit (insertRow X 8000 (mask 9 3)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h3 := insert3 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) b.d hp3 (q+b.a.val+b.b.val+b.c.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).d) _ ((str3 xs).trans (tagStrength _).symm)] at h3
  exact h3

private theorem rowStep4 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val)))
    (hp4 : permits (st4 xs) b.e = true) :
    Hit (insertRow X 40000 (mask 9 4)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h4 := insert4 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) b.e hp4 (q+b.a.val+b.b.val+b.c.val+b.d.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).e) _ ((str4 xs).trans (tagStrength _).symm)] at h4
  exact h4

private theorem rowStep5 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val)))
    (hp5 : permits (st5 xs) b.f = true) :
    Hit (insertRow X 200000 (mask 9 5)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h5 := insert5 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (st5 xs) (st6 xs) (st7 xs) (st8 xs) b.f hp5 (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).f) _ ((str5 xs).trans (tagStrength _).symm)] at h5
  exact h5

private theorem rowStep6 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (st6 xs) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val)))
    (hp6 : permits (st6 xs) b.g = true) :
    Hit (insertRow X 1000000 (mask 9 6)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h6 := insert6 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (st6 xs) (st7 xs) (st8 xs) b.g hp6 (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).g) _ ((str6 xs).trans (tagStrength _).symm)] at h6
  exact h6

private theorem rowStep7 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (st7 xs) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val)))
    (hp7 : permits (st7 xs) b.h = true) :
    Hit (insertRow X 5000000 (mask 9 7)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h7 := insert7 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (st7 xs) (st8 xs) b.h hp7 (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).h) _ ((str7 xs).trans (tagStrength _).symm)] at h7
  exact h7

private theorem rowStep8 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (st8 xs) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val)))
    (hp8 : permits (st8 xs) b.i = true) :
    Hit (insertRow X 25000000 (mask 9 8)) (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h8 := insert8 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (st8 xs) b.i hp8 (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val) X (by omega) hw
  rw [rawCongr _ (tag (first xs).i) _ ((str8 xs).trans (tagStrength _).symm)] at h8
  exact h8

private theorem rowStep9 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 64 (mask 9 0) (mask 9 8)) (ix (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h9 := prev0 (raw (tag (first xs).a) b.a) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).i) b.i) (tag b.i) (by simp only [rawStrength,tagStrength])] at h9
  exact h9

private theorem rowStep10 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 64 (mask 9 0) (mask 9 1)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h10 := next0 (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).b) b.b) (tag b.b) (by simp only [rawStrength,tagStrength])] at h10
  exact h10

private theorem rowStep11 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 320 (mask 9 1) (mask 9 0)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h11 := prev1 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (raw (tag (first xs).b) b.b) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (tag b.a) (by simp only [absorbStrength,rawStrength,tagStrength])] at h11
  exact h11

private theorem rowStep12 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 320 (mask 9 1) (mask 9 2)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h12 := next1 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).c) b.c) (tag b.c) (by simp only [rawStrength,tagStrength])] at h12
  exact h12

private theorem rowStep13 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 1600 (mask 9 2) (mask 9 1)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h13 := prev2 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (raw (tag (first xs).c) b.c) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (tag b.b) (by simp only [absorbStrength,rawStrength,tagStrength])] at h13
  exact h13

private theorem rowStep14 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 1600 (mask 9 2) (mask 9 3)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h14 := next2 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).d) b.d) (tag b.d) (by simp only [rawStrength,tagStrength])] at h14
  exact h14

private theorem rowStep15 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 8000 (mask 9 3) (mask 9 2)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h15 := prev3 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (raw (tag (first xs).d) b.d) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (tag b.c) (by simp only [absorbStrength,rawStrength,tagStrength])] at h15
  exact h15

private theorem rowStep16 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 8000 (mask 9 3) (mask 9 4)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h16 := next3 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).e) b.e) (tag b.e) (by simp only [rawStrength,tagStrength])] at h16
  exact h16

private theorem rowStep17 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 40000 (mask 9 4) (mask 9 3)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h17 := prev4 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (raw (tag (first xs).e) b.e) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (tag b.d) (by simp only [absorbStrength,rawStrength,tagStrength])] at h17
  exact h17

private theorem rowStep18 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 40000 (mask 9 4) (mask 9 5)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h18 := next4 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).f) b.f) (tag b.f) (by simp only [rawStrength,tagStrength])] at h18
  exact h18

private theorem rowStep19 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 200000 (mask 9 5) (mask 9 4)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h19 := prev5 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (raw (tag (first xs).f) b.f) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (tag b.e) (by simp only [absorbStrength,rawStrength,tagStrength])] at h19
  exact h19

private theorem rowStep20 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 200000 (mask 9 5) (mask 9 6)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h20 := next5 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).g) b.g) (tag b.g) (by simp only [rawStrength,tagStrength])] at h20
  exact h20

private theorem rowStep21 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 1000000 (mask 9 6) (mask 9 5)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h21 := prev6 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (raw (tag (first xs).g) b.g) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (tag b.f) (by simp only [absorbStrength,rawStrength,tagStrength])] at h21
  exact h21

private theorem rowStep22 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 1000000 (mask 9 6) (mask 9 7)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h22 := next6 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).h) b.h) (tag b.h) (by simp only [rawStrength,tagStrength])] at h22
  exact h22

private theorem rowStep23 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 5000000 (mask 9 7) (mask 9 6)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h23 := prev7 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (raw (tag (first xs).h) b.h) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (tag b.g) (by simp only [absorbStrength,rawStrength,tagStrength])] at h23
  exact h23

private theorem rowStep24 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 5000000 (mask 9 7) (mask 9 8)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h24 := next7 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (raw (tag (first xs).i) b.i) (tag b.i) (by simp only [rawStrength,tagStrength])] at h24
  exact h24

private theorem rowStep25 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 25000000 (mask 9 8) (mask 9 7)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (absorb (raw (tag (first xs).i) b.i) (tag b.h)) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h25 := prev8 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (raw (tag (first xs).i) b.i) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (tag b.h) (by simp only [absorbStrength,rawStrength,tagStrength])] at h25
  exact h25

private theorem rowStep26 (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (absorb (raw (tag (first xs).i) b.i) (tag b.h)) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)))
    :
    Hit (edgeRow X 25000000 (mask 9 8) (mask 9 0)) (ix (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (absorb (absorb (raw (tag (first xs).i) b.i) (tag b.h)) (tag b.a)) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val)) := by
  have hv0 := b.a.isLt
  have hv1 := b.b.isLt
  have hv2 := b.c.isLt
  have hv3 := b.d.isLt
  have hv4 := b.e.isLt
  have hv5 := b.f.isLt
  have hv6 := b.g.isLt
  have hv7 := b.h.isLt
  have hv8 := b.i.isLt
  have h26 := next8 (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (absorb (absorb (raw (tag (first xs).b) b.b) (tag b.a)) (tag b.c)) (absorb (absorb (raw (tag (first xs).c) b.c) (tag b.b)) (tag b.d)) (absorb (absorb (raw (tag (first xs).d) b.d) (tag b.c)) (tag b.e)) (absorb (absorb (raw (tag (first xs).e) b.e) (tag b.d)) (tag b.f)) (absorb (absorb (raw (tag (first xs).f) b.f) (tag b.e)) (tag b.g)) (absorb (absorb (raw (tag (first xs).g) b.g) (tag b.f)) (tag b.h)) (absorb (absorb (raw (tag (first xs).h) b.h) (tag b.g)) (tag b.i)) (absorb (raw (tag (first xs).i) b.i) (tag b.h)) (q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val) X (by omega) hw
  rw [absorbCongr _ (absorb (absorb (raw (tag (first xs).a) b.a) (tag b.i)) (tag b.b)) (tag b.a) (by simp only [absorbStrength,rawStrength,tagStrength])] at h26
  exact h26

private theorem foldSteps (ins : Nat → Nat → (D → Nat) → Nat)
    (edge : Nat → Nat → (D → Nat) → (D → Nat) → Nat) (M : Nat → D → Nat) (X : Nat) :
    (List.range 9).foldl (fun v j =>
      edge (edge v (64*5^j) (M j) (M ((j+9-1)%9)))
        (64*5^j) (M j) (M ((j+1)%9)))
      ((List.range 9).foldl (fun v j => ins v (64*5^j) (M j)) X) =
    edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (edge (ins (ins (ins (ins (ins (ins (ins (ins (ins (X) 64 (M 0)) 320 (M 1)) 1600 (M 2)) 8000 (M 3)) 40000 (M 4)) 200000 (M 5)) 1000000 (M 6)) 5000000 (M 7)) 25000000 (M 8)) 64 (M 0) (M 8)) 64 (M 0) (M 1)) 320 (M 1) (M 0)) 320 (M 1) (M 2)) 1600 (M 2) (M 1)) 1600 (M 2) (M 3)) 8000 (M 3) (M 2)) 8000 (M 3) (M 4)) 40000 (M 4) (M 3)) 40000 (M 4) (M 5)) 200000 (M 5) (M 4)) 200000 (M 5) (M 6)) 1000000 (M 6) (M 5)) 1000000 (M 6) (M 7)) 5000000 (M 7) (M 6)) 5000000 (M 7) (M 8)) 25000000 (M 8) (M 7)) 25000000 (M 8) (M 0) := by rfl

private theorem advanceHit (xs : List Col) (b : Col) (q X : Nat) (hq : q ≤ 30)
    (hw : Hit X (ix (st0 xs) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q)))
    (hp0 : permits (st0 xs) b.a = true)
    (hp1 : permits (st1 xs) b.b = true)
    (hp2 : permits (st2 xs) b.c = true)
    (hp3 : permits (st3 xs) b.d = true)
    (hp4 : permits (st4 xs) b.e = true)
    (hp5 : permits (st5 xs) b.f = true)
    (hp6 : permits (st6 xs) b.g = true)
    (hp7 : permits (st7 xs) b.h = true)
    (hp8 : permits (st8 xs) b.i = true) :
    Hit (advance 9 X) (ix (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) (q+wt b)) := by
  unfold advance edgeAll insertAll
  rw [foldSteps]
  let x0 := insertRow X 64 (mask 9 0)
  have h0 := rowStep0 xs b q X hq hw hp0
  let x1 := insertRow x0 320 (mask 9 1)
  have h1 := rowStep1 xs b q x0 hq h0 hp1
  let x2 := insertRow x1 1600 (mask 9 2)
  have h2 := rowStep2 xs b q x1 hq h1 hp2
  let x3 := insertRow x2 8000 (mask 9 3)
  have h3 := rowStep3 xs b q x2 hq h2 hp3
  let x4 := insertRow x3 40000 (mask 9 4)
  have h4 := rowStep4 xs b q x3 hq h3 hp4
  let x5 := insertRow x4 200000 (mask 9 5)
  have h5 := rowStep5 xs b q x4 hq h4 hp5
  let x6 := insertRow x5 1000000 (mask 9 6)
  have h6 := rowStep6 xs b q x5 hq h5 hp6
  let x7 := insertRow x6 5000000 (mask 9 7)
  have h7 := rowStep7 xs b q x6 hq h6 hp7
  let x8 := insertRow x7 25000000 (mask 9 8)
  have h8 := rowStep8 xs b q x7 hq h7 hp8
  let x9 := edgeRow x8 64 (mask 9 0) (mask 9 8)
  have h9 := rowStep9 xs b q x8 hq h8
  let x10 := edgeRow x9 64 (mask 9 0) (mask 9 1)
  have h10 := rowStep10 xs b q x9 hq h9
  let x11 := edgeRow x10 320 (mask 9 1) (mask 9 0)
  have h11 := rowStep11 xs b q x10 hq h10
  let x12 := edgeRow x11 320 (mask 9 1) (mask 9 2)
  have h12 := rowStep12 xs b q x11 hq h11
  let x13 := edgeRow x12 1600 (mask 9 2) (mask 9 1)
  have h13 := rowStep13 xs b q x12 hq h12
  let x14 := edgeRow x13 1600 (mask 9 2) (mask 9 3)
  have h14 := rowStep14 xs b q x13 hq h13
  let x15 := edgeRow x14 8000 (mask 9 3) (mask 9 2)
  have h15 := rowStep15 xs b q x14 hq h14
  let x16 := edgeRow x15 8000 (mask 9 3) (mask 9 4)
  have h16 := rowStep16 xs b q x15 hq h15
  let x17 := edgeRow x16 40000 (mask 9 4) (mask 9 3)
  have h17 := rowStep17 xs b q x16 hq h16
  let x18 := edgeRow x17 40000 (mask 9 4) (mask 9 5)
  have h18 := rowStep18 xs b q x17 hq h17
  let x19 := edgeRow x18 200000 (mask 9 5) (mask 9 4)
  have h19 := rowStep19 xs b q x18 hq h18
  let x20 := edgeRow x19 200000 (mask 9 5) (mask 9 6)
  have h20 := rowStep20 xs b q x19 hq h19
  let x21 := edgeRow x20 1000000 (mask 9 6) (mask 9 5)
  have h21 := rowStep21 xs b q x20 hq h20
  let x22 := edgeRow x21 1000000 (mask 9 6) (mask 9 7)
  have h22 := rowStep22 xs b q x21 hq h21
  let x23 := edgeRow x22 5000000 (mask 9 7) (mask 9 6)
  have h23 := rowStep23 xs b q x22 hq h22
  let x24 := edgeRow x23 5000000 (mask 9 7) (mask 9 8)
  have h24 := rowStep24 xs b q x23 hq h23
  let x25 := edgeRow x24 25000000 (mask 9 8) (mask 9 7)
  have h25 := rowStep25 xs b q x24 hq h24
  let x26 := edgeRow x25 25000000 (mask 9 8) (mask 9 0)
  have h26 := rowStep26 xs b q x25 hq h25
  have eqBudget : q+b.a.val+b.b.val+b.c.val+b.d.val+b.e.val+b.f.val+b.g.val+b.h.val+b.i.val = q+wt b := by simp only [wt,Nat.add_assoc]
  exact castHit (congrArg (ix (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs))) eqBudget) h26
private abbrev F := profiles 9 30 12 value

private theorem invariant (cert : ∀ n, Good 9 30 12 value n) (xs : List Col) (a : Col) (hl : LegalFrom a xs) :
    (∃ q, q ≤ 30 ∧ value xs.length+q ≤ cost xs+12 ∧ Hit (F xs.length) (ix (st0 xs) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) (q))) ∧
    permits (st0 xs) a.a = true ∧ permits (st1 xs) a.b = true ∧ permits (st2 xs) a.c = true ∧ permits (st3 xs) a.d = true ∧ permits (st4 xs) a.e = true ∧ permits (st5 xs) a.f = true ∧ permits (st6 xs) a.g = true ∧ permits (st7 xs) a.h = true ∧ permits (st8 xs) a.i = true := by
  induction xs generalizing a with
  | nil =>
    exact ⟨⟨12, by decide, by decide, by decide +kernel⟩, ⟨(show permits 0 a.a = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.b = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.c = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.d = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.e = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.f = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.g = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.h = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _), (show permits 0 a.i = true from (by decide : ∀ l : Fin 4, permits 0 l = true) _)⟩⟩
  | cons b xs ih =>
    obtain ⟨⟨q,hq,hcost,hbit⟩,⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩⟩ := ih b hl.2
    obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ := hl.1
    refine ⟨?_, ⟨vertexOK _ _ _ _ _ ha0, vertexOK _ _ _ _ _ ha1, vertexOK _ _ _ _ _ ha2, vertexOK _ _ _ _ _ ha3, vertexOK _ _ _ _ _ ha4, vertexOK _ _ _ _ _ ha5, vertexOK _ _ _ _ _ ha6, vertexOK _ _ _ _ _ ha7, vertexOK _ _ _ _ _ ha8⟩⟩
    let n := xs.length
    let delta := value (n+1)-value n
    let z := q+wt b
    let Y := advance 9 (F n)
    let off := ix (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) (0)
    have H := advanceHit xs b q (F n) hq hbit hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    change Hit Y (ix (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) (z)) at H
    have shift (q' : Nat) : ix (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) (q') = off+q' := address_add _ _
    rw [shift] at H
    have low : delta ≤ z := by
      apply Nat.le_of_not_gt
      intro bad
      have hm := budgetHit (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) z (band delta) (band_hit bad)
      rw [shift] at hm
      exact disjoint_hit (cert n).2 H hm
    have capBit := budgetHit (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) 30 (1 <<< 30) (by decide)
    rw [shift] at capBit
    have allBits (u : Nat) (hu : u ≤ 30) := budgetHit (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) u (band (30+1)) (band_hit (by omega : u < 30+1))
    have hn := norm_hit Y 9 30 delta off z low H capBit (by intro u hu; simpa only [shift] using allBits u hu)
    refine ⟨min 30 (z-delta), Nat.min_le_left _ _, ?_, ?_⟩
    · change value (n+1)+min 30 (z-delta) ≤ wt b + cost xs + 12
      change value n + q ≤ cost xs + 12 at hcost
      dsimp only [z,delta] at low ⊢
      omega
    · change Hit (normalize 9 30 delta Y) (ix (st0 (b::xs)) (st1 (b::xs)) (st2 (b::xs)) (st3 (b::xs)) (st4 (b::xs)) (st5 (b::xs)) (st6 (b::xs)) (st7 (b::xs)) (st8 (b::xs)) (min 30 (z-delta)))
      simpa only [shift] using hn

theorem lowerOfCertificate (cert : ∀ n, Good 9 30 12 value n) (xs : List Col) (h : LegalFrom zero xs) : value xs.length ≤ cost xs := by
  obtain ⟨⟨q,hq,hw,hb⟩,⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩⟩ := invariant cert xs zero h
  apply Nat.le_of_not_gt
  intro bad
  have ht := terminalHit (st0 xs) (st1 xs) (st2 xs) (st3 xs) (st4 xs) (st5 xs) (st6 xs) (st7 xs) (st8 xs) q (band_hit (by omega)) hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  exact disjoint_hit (cert xs.length).1 hb ht

end Cylinder9Bridge
