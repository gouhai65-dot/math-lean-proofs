import Std

/- Exact optimal slack corrections for the lattice quotient of C₃ □ P₄.
   The graph-to-lattice reduction is proved separately in large-strength.tex. -/
namespace CylinderResidue

def shift (i : Fin 4) : Fin 55 :=
  match i.val with
  | 0 => 1
  | 1 => 52
  | 2 => 8
  | _ => 34

def price (i : Fin 4) : Nat :=
  if i.val == 0 || i.val == 3 then 3 else 2

def entry : List Nat → Nat → Nat
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: rest, n+1 => entry rest n

def potential (r : Fin 55) : Nat :=
  entry [0,3,6,9,12,4,7,10,2,5,8,11,14,6,9,12,4,7,10,13,16,8,11,14,6,9,12,15,
   7,10,13,5,8,11,3,6,9,12,15,7,10,13,5,8,11,14,6,9,12,4,7,10,2,5,8] r.val

def dest : List (Fin 4) → Fin 55
  | [] => 0
  | i :: rest => dest rest + shift i

def expense : List (Fin 4) → Nat
  | [] => 0
  | i :: rest => expense rest + price i

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem edges : ∀ (r : Fin 55) (i : Fin 4),
    potential (r + shift i) ≤ potential r + price i := by decide

theorem lower (l : List (Fin 4)) : potential (dest l) ≤ expense l := by
  induction l with
  | nil => decide
  | cons i rest ih =>
    exact Nat.le_trans (edges (dest rest) i) (Nat.add_le_add_right ih (price i))

def target (r : Fin 11) : Fin 55 := ⟨(45*r.val)%55, Nat.mod_lt _ (by decide)⟩

def correction (r : Fin 11) : Nat :=
  entry [0,14,6,9,12,4,7,10,13,16,8] r.val

def witness (r : Fin 11) : List (Fin 4) :=
  match r.val with
  | 0 => []
  | 1 => [2,2,2,2,3,3]
  | 2 => [0,3]
  | 3 => [1,1,1,3]
  | 4 => [1,1,2,3,3]
  | 5 => [1,2]
  | 6 => [2,2,3]
  | 7 => [2,2,2,2,2]
  | 8 => [1,1,1,1,2,3]
  | 9 => [1,1,3,3,3,3]
  | _ => [1,3,3]

private theorem terminals : ∀ r : Fin 11,
    dest (witness r) = target r ∧ expense (witness r) = correction r ∧
    potential (target r) = correction r := by decide

theorem exact_minimum (r : Fin 11) :
    (∃ l : List (Fin 4), dest l = target r ∧ expense l = correction r) ∧
    (∀ l : List (Fin 4), dest l = target r → correction r ≤ expense l) := by
  obtain ⟨hw, hc, hp⟩ := terminals r
  refine ⟨⟨witness r, hw, hc⟩, ?_⟩
  intro l hl
  rw [← hp, ← hl]
  exact lower l

end CylinderResidue
