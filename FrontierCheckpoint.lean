import Lean
import FrontierBits
open FrontierBits Lean Elab Term

/-! These elaborators supply only natural-number data. Soundness comes from
separate kernel-checked equations for every mask, transfer and budget step. -/
elab "maskData% " m:num row:num d:num : term =>
  return mkNatLit (mask m.getNat row.getNat (Fin.ofNat 5 d.getNat))

elab "seedData% " m:num c:num k:num : term =>
  return mkNatLit (seed m.getNat c.getNat k.getNat)

private def readCheckpoint (src : Syntax) : TermElabM Nat := do
  let decl ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some e := decl.value? | throwError "expected a checkpoint definition"
  let some n ← Meta.getNatValue? e | throwError "expected a literal natural-number checkpoint"
  return n

elab "normData% " src:ident m:num cap:num delta:num : term => do
  return mkNatLit (normalize m.getNat cap.getNat delta.getNat (← readCheckpoint src))
