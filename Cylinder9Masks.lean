import FrontierLinks
import FrontierCheckpoint
open FrontierBits
namespace Cylinder9Masks
set_option maxHeartbeats 0
private noncomputable def row0 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 0 0
  | 1 => maskData% 9 0 1
  | 2 => maskData% 9 0 2
  | 3 => maskData% 9 0 3
  | _ => maskData% 9 0 4
private theorem rowEq0 : ∀ d : D, mask 9 0 d = row0 d := by decide +kernel
private noncomputable def row1 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 1 0
  | 1 => maskData% 9 1 1
  | 2 => maskData% 9 1 2
  | 3 => maskData% 9 1 3
  | _ => maskData% 9 1 4
private theorem rowEq1 : ∀ d : D, mask 9 1 d = row1 d := by decide +kernel
private noncomputable def row2 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 2 0
  | 1 => maskData% 9 2 1
  | 2 => maskData% 9 2 2
  | 3 => maskData% 9 2 3
  | _ => maskData% 9 2 4
private theorem rowEq2 : ∀ d : D, mask 9 2 d = row2 d := by decide +kernel
private noncomputable def row3 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 3 0
  | 1 => maskData% 9 3 1
  | 2 => maskData% 9 3 2
  | 3 => maskData% 9 3 3
  | _ => maskData% 9 3 4
private theorem rowEq3 : ∀ d : D, mask 9 3 d = row3 d := by decide +kernel
private noncomputable def row4 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 4 0
  | 1 => maskData% 9 4 1
  | 2 => maskData% 9 4 2
  | 3 => maskData% 9 4 3
  | _ => maskData% 9 4 4
private theorem rowEq4 : ∀ d : D, mask 9 4 d = row4 d := by decide +kernel
private noncomputable def row5 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 5 0
  | 1 => maskData% 9 5 1
  | 2 => maskData% 9 5 2
  | 3 => maskData% 9 5 3
  | _ => maskData% 9 5 4
private theorem rowEq5 : ∀ d : D, mask 9 5 d = row5 d := by decide +kernel
private noncomputable def row6 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 6 0
  | 1 => maskData% 9 6 1
  | 2 => maskData% 9 6 2
  | 3 => maskData% 9 6 3
  | _ => maskData% 9 6 4
private theorem rowEq6 : ∀ d : D, mask 9 6 d = row6 d := by decide +kernel
private noncomputable def row7 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 7 0
  | 1 => maskData% 9 7 1
  | 2 => maskData% 9 7 2
  | 3 => maskData% 9 7 3
  | _ => maskData% 9 7 4
private theorem rowEq7 : ∀ d : D, mask 9 7 d = row7 d := by decide +kernel
private noncomputable def row8 (d : D) : Nat := match d.val with
  | 0 => maskData% 9 8 0
  | 1 => maskData% 9 8 1
  | 2 => maskData% 9 8 2
  | 3 => maskData% 9 8 3
  | _ => maskData% 9 8 4
private theorem rowEq8 : ∀ d : D, mask 9 8 d = row8 d := by decide +kernel
private noncomputable def digits (j : Nat) : D → Nat := match j with
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | t => mask 9 t
private theorem maskEq : mask 9 = digits := by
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
  | 8 => exact rowEq8 d
  | n+9 => rfl
noncomputable def block0 (x : Nat) := (insertRow (insertRow x 64 (digits 0)) 320 (digits 1))
noncomputable def block1 (x : Nat) := (insertRow (insertRow x 1600 (digits 2)) 8000 (digits 3))
noncomputable def block2 (x : Nat) := (insertRow (insertRow x 40000 (digits 4)) 200000 (digits 5))
noncomputable def block3 (x : Nat) := (insertRow (insertRow x 1000000 (digits 6)) 5000000 (digits 7))
noncomputable def block4 (x : Nat) := (edgeRow (insertRow x 25000000 (digits 8)) 64 (digits 0) (digits 8))
noncomputable def block5 (x : Nat) := (edgeRow (edgeRow x 64 (digits 0) (digits 1)) 320 (digits 1) (digits 0))
noncomputable def block6 (x : Nat) := (edgeRow (edgeRow x 320 (digits 1) (digits 2)) 1600 (digits 2) (digits 1))
noncomputable def block7 (x : Nat) := (edgeRow (edgeRow x 1600 (digits 2) (digits 3)) 8000 (digits 3) (digits 2))
noncomputable def block8 (x : Nat) := (edgeRow (edgeRow x 8000 (digits 3) (digits 4)) 40000 (digits 4) (digits 3))
noncomputable def block9 (x : Nat) := (edgeRow (edgeRow x 40000 (digits 4) (digits 5)) 200000 (digits 5) (digits 4))
noncomputable def block10 (x : Nat) := (edgeRow (edgeRow x 200000 (digits 5) (digits 6)) 1000000 (digits 6) (digits 5))
noncomputable def block11 (x : Nat) := (edgeRow (edgeRow x 1000000 (digits 6) (digits 7)) 5000000 (digits 7) (digits 6))
noncomputable def block12 (x : Nat) := (edgeRow (edgeRow x 5000000 (digits 7) (digits 8)) 25000000 (digits 8) (digits 7))
noncomputable def block13 (x : Nat) := (edgeRow x 25000000 (digits 8) (digits 0))
private theorem foldRows (I : Nat → Nat → (D → Nat) → Nat)
    (E : Nat → Nat → (D → Nat) → (D → Nat) → Nat) (M : Nat → D → Nat) (x : Nat) :
    (List.range 9).foldl (fun v j =>
      E (E v (64*5^j) (M j) (M ((j+9-1)%9))) (64*5^j) (M j) (M ((j+1)%9)))
      ((List.range 9).foldl (fun v j => I v (64*5^j) (M j)) x) = (E (E (E (E (E (E (E (E (E (E (E (E (E (E (E (E (E (E (I (I (I (I (I (I (I (I (I x 64 (M 0)) 320 (M 1)) 1600 (M 2)) 8000 (M 3)) 40000 (M 4)) 200000 (M 5)) 1000000 (M 6)) 5000000 (M 7)) 25000000 (M 8)) 64 (M 0) (M 8)) 64 (M 0) (M 1)) 320 (M 1) (M 0)) 320 (M 1) (M 2)) 1600 (M 2) (M 1)) 1600 (M 2) (M 3)) 8000 (M 3) (M 2)) 8000 (M 3) (M 4)) 40000 (M 4) (M 3)) 40000 (M 4) (M 5)) 200000 (M 5) (M 4)) 200000 (M 5) (M 6)) 1000000 (M 6) (M 5)) 1000000 (M 6) (M 7)) 5000000 (M 7) (M 6)) 5000000 (M 7) (M 8)) 25000000 (M 8) (M 7)) 25000000 (M 8) (M 0)) := rfl
private theorem expanded (x : Nat) : advance 9 x = (block13 (block12 (block11 (block10 (block9 (block8 (block7 (block6 (block5 (block4 (block3 (block2 (block1 (block0 x)))))))))))))) :=
  (congrArg (fun M => transferWith 9 M x) maskEq).trans (foldRows insertRow edgeRow digits x)
theorem blocks {x b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat}
    (h0 : block0 x = b0)
    (h1 : block1 b0 = b1)
    (h2 : block2 b1 = b2)
    (h3 : block3 b2 = b3)
    (h4 : block4 b3 = b4)
    (h5 : block5 b4 = b5)
    (h6 : block6 b5 = b6)
    (h7 : block7 b6 = b7)
    (h8 : block8 b7 = b8)
    (h9 : block9 b8 = b9)
    (h10 : block10 b9 = b10)
    (h11 : block11 b10 = b11)
    (h12 : block12 b11 = b12)
    (h13 : block13 b12 = b13)
    : advance 9 x = b13 := by
  have t0 := h0
  have t1 := (congrArg block1 t0).trans h1
  have t2 := (congrArg block2 t1).trans h2
  have t3 := (congrArg block3 t2).trans h3
  have t4 := (congrArg block4 t3).trans h4
  have t5 := (congrArg block5 t4).trans h5
  have t6 := (congrArg block6 t5).trans h6
  have t7 := (congrArg block7 t6).trans h7
  have t8 := (congrArg block8 t7).trans h8
  have t9 := (congrArg block9 t8).trans h9
  have t10 := (congrArg block10 t9).trans h10
  have t11 := (congrArg block11 t10).trans h11
  have t12 := (congrArg block12 t11).trans h12
  have t13 := (congrArg block13 t12).trans h13
  exact (expanded x).trans t13
end Cylinder9Masks
