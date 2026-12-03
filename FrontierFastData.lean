import FrontierCheckpoint
open Lean Elab Term FrontierBits

/-! Generate candidate frontier states using cached row masks. The certificate
checks every candidate against the original transfer by kernel reduction. -/
private abbrev Masks := Array (Array Nat)
private initialize maskCache : IO.Ref (Option (Nat × Masks)) ← IO.mkRef none

private def getMasks (w : Nat) : IO Masks := do
  if let some (m, masks) ← maskCache.get then
    if m == w then return masks
  let masks := (Array.range w).map fun r =>
    (Array.range 5).map fun d => mask w r (Fin.ofNat 5 d)
  maskCache.set (some (w, masks))
  return masks

private def insertFast (x s : Nat) (ms : Array Nat) : Nat := Id.run do
  let u := (Array.range 5).map fun d => (x &&& ms[d]!) >>> (d*s)
  let defenders := u[3]! ||| u[4]!
  let eligible := u[0]! ||| u[1]! ||| defenders
  return u[4]! ||| (defenders <<< 1) ||| ((u[3]! ||| (u[0]! <<< 1)) <<< s) |||
         (u[0]! <<< (2*s)) ||| (eligible <<< (3*s+2)) |||
         ((eligible ||| u[2]!) <<< (4*s+3))

private def edgeFast (x s : Nat) (ms ns : Array Nat) :=
  (x &&& (ms[0]! ||| ms[3]! ||| ms[4]! ||| ns[0]! ||| ns[1]! ||| ns[2]!)) |||
  ((x &&& ((ms[1]! &&& (ns[3]! ||| ns[4]!)) ||| (ms[2]! &&& ns[3]!))) >>> s) |||
  ((x &&& ms[2]! &&& ns[4]!) >>> (2*s))

elab "rowsFast% " src:ident m:num start:num stop:num : term => do
  let decl ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some e := decl.value? | throwError "expected a checkpoint definition"
  let some x ← Meta.getNatValue? e | throwError "expected a numeral"
  let w := m.getNat
  let masks ← getMasks w
  let mut y := x
  for i in [start.getNat:stop.getNat] do
    if i < w then
      y := insertFast y (64*5^i) masks[i]!
    else
      let r := (i-w)/2
      let adj := if (i-w)%2 == 0 then (r+w-1)%w else (r+1)%w
      y := edgeFast y (64*5^r) masks[r]! masks[adj]!
  return mkNatLit y
