import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation

/-! Submit the computed packed state equality to the kernel as a closed reflexivity receipt. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Lean Elab in
elab "ordinaryStateReceipt% " label:str endpoint:ident : term <= expected => do
  let name ← realizeGlobalConstNoOverloadWithInfo endpoint
  let state := mkConst ``PackedState
  let result := mkApp (mkConst ``Option [Level.zero]) state
  let value := mkApp2 (mkConst ``Option.some [Level.zero]) state (mkConst name)
  let proof := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) result value
  let receipt ← mkFreshUserName `ordinaryStateReceipt
  let start ← IO.monoNanosNow
  addDecl (.thmDecl {name := receipt, levelParams := [], type := expected, value := proof})
  let stop ← IO.monoNanosNow
  logInfo m!"Ordinary state receipt {label.getString} {(stop-start)/1000} microseconds"
  return mkConst receipt

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

