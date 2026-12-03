import FrontierLinks
import FrontierCheckpoint
open FrontierBits
namespace Cylinder8Masks
set_option maxHeartbeats 0
private noncomputable def row0 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 0 0
  | 1 => maskData% 8 0 1
  | 2 => maskData% 8 0 2
  | 3 => maskData% 8 0 3
  | _ => maskData% 8 0 4
private theorem rowEq0 : ∀ d : D, mask 8 0 d = row0 d := by decide +kernel
private noncomputable def row1 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 1 0
  | 1 => maskData% 8 1 1
  | 2 => maskData% 8 1 2
  | 3 => maskData% 8 1 3
  | _ => maskData% 8 1 4
private theorem rowEq1 : ∀ d : D, mask 8 1 d = row1 d := by decide +kernel
private noncomputable def row2 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 2 0
  | 1 => maskData% 8 2 1
  | 2 => maskData% 8 2 2
  | 3 => maskData% 8 2 3
  | _ => maskData% 8 2 4
private theorem rowEq2 : ∀ d : D, mask 8 2 d = row2 d := by decide +kernel
private noncomputable def row3 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 3 0
  | 1 => maskData% 8 3 1
  | 2 => maskData% 8 3 2
  | 3 => maskData% 8 3 3
  | _ => maskData% 8 3 4
private theorem rowEq3 : ∀ d : D, mask 8 3 d = row3 d := by decide +kernel
private noncomputable def row4 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 4 0
  | 1 => maskData% 8 4 1
  | 2 => maskData% 8 4 2
  | 3 => maskData% 8 4 3
  | _ => maskData% 8 4 4
private theorem rowEq4 : ∀ d : D, mask 8 4 d = row4 d := by decide +kernel
private noncomputable def row5 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 5 0
  | 1 => maskData% 8 5 1
  | 2 => maskData% 8 5 2
  | 3 => maskData% 8 5 3
  | _ => maskData% 8 5 4
private theorem rowEq5 : ∀ d : D, mask 8 5 d = row5 d := by decide +kernel
private noncomputable def row6 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 6 0
  | 1 => maskData% 8 6 1
  | 2 => maskData% 8 6 2
  | 3 => maskData% 8 6 3
  | _ => maskData% 8 6 4
private theorem rowEq6 : ∀ d : D, mask 8 6 d = row6 d := by decide +kernel
private noncomputable def row7 (d : D) : Nat := match d.val with
  | 0 => maskData% 8 7 0
  | 1 => maskData% 8 7 1
  | 2 => maskData% 8 7 2
  | 3 => maskData% 8 7 3
  | _ => maskData% 8 7 4
private theorem rowEq7 : ∀ d : D, mask 8 7 d = row7 d := by decide +kernel
private noncomputable def digits (j : Nat) : D → Nat := match j with
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | t => mask 8 t
private theorem maskEq : mask 8 = digits := by
  funext j d
  match j with
  | 0 => exact rowEq0 d
  | 1 => exact rowEq1 d
  | 2 => exact rowEq2 d
  | 3 => exact rowEq3 d
  | 4 => exact rowEq4 d
  | 5 => exact rowEq5 d
  | 6 => exact rowEq6 d
  | 7 => exact rowEq7 d
  | n+8 => rfl
noncomputable def block0 (x : Nat) := (insertRow (insertRow (insertRow (insertRow x 64 (digits 0)) 320 (digits 1)) 1600 (digits 2)) 8000 (digits 3))
noncomputable def block1 (x : Nat) := (insertRow (insertRow (insertRow (insertRow x 40000 (digits 4)) 200000 (digits 5)) 1000000 (digits 6)) 5000000 (digits 7))
noncomputable def block2 (x : Nat) := (edgeRow (edgeRow (edgeRow (edgeRow x 64 (digits 0) (digits 7)) 64 (digits 0) (digits 1)) 320 (digits 1) (digits 0)) 320 (digits 1) (digits 2))
noncomputable def block3 (x : Nat) := (edgeRow (edgeRow (edgeRow (edgeRow x 1600 (digits 2) (digits 1)) 1600 (digits 2) (digits 3)) 8000 (digits 3) (digits 2)) 8000 (digits 3) (digits 4))
noncomputable def block4 (x : Nat) := (edgeRow (edgeRow (edgeRow (edgeRow x 40000 (digits 4) (digits 3)) 40000 (digits 4) (digits 5)) 200000 (digits 5) (digits 4)) 200000 (digits 5) (digits 6))
noncomputable def block5 (x : Nat) := (edgeRow (edgeRow (edgeRow (edgeRow x 1000000 (digits 6) (digits 5)) 1000000 (digits 6) (digits 7)) 5000000 (digits 7) (digits 6)) 5000000 (digits 7) (digits 0))
private theorem foldRows (I : Nat → Nat → (D → Nat) → Nat)
    (E : Nat → Nat → (D → Nat) → (D → Nat) → Nat) (M : Nat → D → Nat) (x : Nat) :
    (List.range 8).foldl (fun v j =>
      E (E v (64*5^j) (M j) (M ((j+8-1)%8))) (64*5^j) (M j) (M ((j+1)%8)))
      ((List.range 8).foldl (fun v j => I v (64*5^j) (M j)) x) = (E (E (E (E (E (E (E (E (E (E (E (E (E (E (E (E (I (I (I (I (I (I (I (I x 64 (M 0)) 320 (M 1)) 1600 (M 2)) 8000 (M 3)) 40000 (M 4)) 200000 (M 5)) 1000000 (M 6)) 5000000 (M 7)) 64 (M 0) (M 7)) 64 (M 0) (M 1)) 320 (M 1) (M 0)) 320 (M 1) (M 2)) 1600 (M 2) (M 1)) 1600 (M 2) (M 3)) 8000 (M 3) (M 2)) 8000 (M 3) (M 4)) 40000 (M 4) (M 3)) 40000 (M 4) (M 5)) 200000 (M 5) (M 4)) 200000 (M 5) (M 6)) 1000000 (M 6) (M 5)) 1000000 (M 6) (M 7)) 5000000 (M 7) (M 6)) 5000000 (M 7) (M 0)) := rfl
private theorem expanded (x : Nat) : advance 8 x = (block5 (block4 (block3 (block2 (block1 (block0 x)))))) :=
  (congrArg (fun M => transferWith 8 M x) maskEq).trans (foldRows insertRow edgeRow digits x)
theorem blocks {x b0 b1 b2 b3 b4 b5 : Nat}
    (h0 : block0 x = b0)
    (h1 : block1 b0 = b1)
    (h2 : block2 b1 = b2)
    (h3 : block3 b2 = b3)
    (h4 : block4 b3 = b4)
    (h5 : block5 b4 = b5)
    : advance 8 x = b5 := by
  have t0 := h0
  have t1 := (congrArg block1 t0).trans h1
  have t2 := (congrArg block2 t1).trans h2
  have t3 := (congrArg block3 t2).trans h3
  have t4 := (congrArg block4 t3).trans h4
  have t5 := (congrArg block5 t4).trans h5
  exact (expanded x).trans t5
end Cylinder8Masks
