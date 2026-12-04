import OppermannP2.FiniteTerminalHard.Through1600
import LegendreP2.ProofNumeral

/-! Export the two checked hard columns for comparison with the numerical scout. -/

open Lean Meta Elab Command
open LegendreP2 LegendreP2.FiniteSieve OppermannP2.HalfTerminalQuadratic.HardReplay

elab "exportTerminalHard" : command => liftTermElabM do
  let some path ← IO.getEnv "OPPERMANN_TERMINAL_HARD_EXPORT" |
    throwError "OPPERMANN_TERMINAL_HARD_EXPORT must name the output file"
  let args := (←getConstInfo ``Through1600.output).value!.getAppArgs
  let some positive := ProofNumeral.read? args[0]! | throwError "missing packed positive column"
  let some negative := ProofNumeral.read? args[1]! | throwError "missing packed negative column"
  let mut bytes := ByteArray.empty
  for column in [positive,negative] do
    for i in [:OppermannP2.HalfTerminalQuadratic.terminalHigh+1] do
      let word := SimdWords.digit column i
      unless word < 2^63 do throwError "hard column does not fit in int64"
      for j in [:8] do
        bytes := bytes.push ((word >>> (8*j)).toUInt8)
  IO.FS.writeBinFile path bytes

exportTerminalHard
