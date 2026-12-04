import TerminalPackedPilot.ThirdFull

open Lean Elab Command OppermannP2.HalfTerminalQuadratic
open LegendreP2.FiniteSieve.SimdWords (digit)

/-! Export the already checked state for the candidate generator. -/
run_cmd do
  let some path ← IO.getEnv "OPPERMANN_QUADRATIC_STAGE3_EXPORT"
    | throwError "set OPPERMANN_QUADRATIC_STAGE3_EXPORT"
  let some (.defnInfo state) := (← getEnv).find? ``OppermannPackedStagePilot.third
    | throwError "missing checked stage 3"
  let raw := state.value.getAppArgs.toList.flatMap (fun pair => pair.getAppArgs.toList)
  let words ← raw.toArray.mapM fun word => do
    let .lit (.natVal n) := word | throwError "expected a literal state word"
    pure n
  unless words.size=10 do throwError "incorrect state column count"
  let mut bytes := ByteArray.emptyWithCapacity (17024*80)
  for lane in [0:17024] do
    for column in [0:10] do
      let raw := digit words[column]! lane
      let signed : ℤ := if column=0 then raw else if column=1 then -(raw:ℤ) else (raw:ℤ)-2^72
      unless signed.natAbs < 2^63 do throwError "stage word exceeds signed file format"
      let encoded := 2*signed.natAbs + if signed < 0 then 1 else 0
      for b in [0:8] do
        bytes := bytes.push (UInt8.ofNat (encoded >>> (8*b)))
  IO.FS.writeBinFile path bytes
