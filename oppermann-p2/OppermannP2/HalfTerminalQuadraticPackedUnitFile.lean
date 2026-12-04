import OppermannP2.HalfTerminalQuadraticPackedUnitSchedule

/-! File-backed numerals and kernel comparisons for generated unit-axis stages. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitReplay

open Lean Elab Term LegendreP2
open LegendreP2.Joint.Packed (biasWord)
open PackedUnitTruncation.Stage1601 (count)
open private packedWord from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
open private readWords from OppermannP2.HalfTerminalFiveFeeWords
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

elab "unitStageColumn%" file:str column:num signed:ident : term => do
  let some directory := (System.FilePath.mk (←getFileName)).parent
    | throwError "missing packed stage source directory"
  let raw ← IO.FS.readBinFile (directory / ".." / file.getString)
  let index := column.getNat
  unless raw.size%(8*count)=0 && (index+1)*8*count ≤ raw.size do
    throwError "incorrect packed stage column"
  let shifted := packedWord raw (8*index*count) 0 count
  return mkRawNatLit (if signed.getId.toString=="unsigned" then shifted-biasWord count else shifted)

elab "unitWindowColumn%" file:str lanes:num column:num : term => do
  let some directory := (System.FilePath.mk (←getFileName)).parent
    | throwError "missing packed window source directory"
  let size := lanes.getNat
  unless 0 < size && size ≤ count do throwError "invalid packed window length"
  let raw ← IO.FS.readBinFile (directory / ".." / file.getString)
  let index := column.getNat
  unless raw.size%(20*size)=0 && (index+1)*20*size ≤ raw.size do
    throwError "incorrect packed window column"
  return mkRawNatLit (readWords raw (20*index*size) 20 0 size)

elab "checkPackedUnit%" label:str result:term : term <= expected => do
  let rhs ← elabTerm result none
  synthesizeSyntheticMVarsNoPostponing
  let start ← IO.monoNanosNow
  let receipt ← checkReceiptEquality expected (←instantiateMVars rhs)
  let stop ← IO.monoNanosNow
  IO.println s!"Packed unit stage {label.getString} {(stop-start)/1000} microseconds"
  return receipt

end OppermannP2.HalfTerminalQuadratic.PackedUnitReplay
