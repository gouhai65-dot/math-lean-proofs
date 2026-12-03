import Cylinder6Lower
import Cylinder7Lower
import Cylinder8Lower
import Cylinder9Lower

#print axioms Cylinder6Lower.exactNumber
#print axioms Cylinder7Lower.exactNumber
#print axioms Cylinder8Lower.exactNumber
#print axioms Cylinder9Lower.exactNumber
#check Cylinder8Lower.periodicTail
#check Cylinder9Lower.linearTail

private def standard (v p q a b : Fin 4) : Bool :=
  let ns := [p,q,a,b]
  match v.val with
  | 0 => ns.contains 3 || decide (2 ≤ ns.count 2)
  | 1 => ns.any (fun x => decide (2 ≤ x.val))
  | _ => true

example : ∀ v p q a b : Fin 4, Cylinder6Upper.vertex v p q a b = standard v p q a b := by decide +kernel
example : ∀ v p q a b : Fin 4, Cylinder7Upper.vertex v p q a b = standard v p q a b := by decide +kernel
example : ∀ v p q a b : Fin 4, Cylinder8Upper.vertex v p q a b = standard v p q a b := by decide +kernel
example : ∀ v p q a b : Fin 4, Cylinder9Upper.vertex v p q a b = standard v p q a b := by decide +kernel

example : (List.range 3).map (fun i => Cylinder6Upper.value (i+1)) = [6,11,15] := by decide
example : (List.range 6).map (fun i => Cylinder7Upper.value (i+1)) = [8,12,18,21,27,32] := by decide
example : (List.range 21).map (fun i => Cylinder8Upper.value (i+1)) =
    [8,12,18,24,29,35,40,46,51,57,62,68,73,79,84,90,95,100,106,112,117] := by decide
example : (List.range 4).map (fun i => Cylinder9Upper.value (i+1)) = [9,15,21,28] := by decide
