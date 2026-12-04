import OppermannP2.HalfTerminalQuadraticLatePackedHead

/-! Load integers for a stock replay. The kernel checks the complete replay equality. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Lean Elab Term
open private projectRoot from OppermannP2.HalfTerminalQuadraticOrdinaryPackedData
open private packedWord from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601

set_option Elab.async false
set_option compiler.relaxedMetaCheck true

private def readBytes (path : String) : TermElabM ByteArray := do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing source directory"
  IO.FS.readBinFile ((← projectRoot dir) / path)

private partial def readPacked (bytes : ByteArray) (offset size : ℕ) : ℕ :=
  if size ≤ 1 then
    if size = 0 then 0 else bytes[offset]!.toNat
  else
    let half := size/2
    readPacked bytes offset half + (readPacked bytes (offset+half) (size-half) <<< (8*half))

elab "lateStockHead%" path:str start:num count:num : term => do
  let raw ← readBytes path.getString
  let size := 20*count.getNat
  unless raw.size = 3*size do throwError "incorrect head observation length"
  return mkApp4 (mkConst ``LateHeadReads.mk) (mkNatLit start.getNat)
    (mkRawNatLit (readPacked raw 0 size)) (mkRawNatLit (readPacked raw size size))
    (mkRawNatLit (readPacked raw (2*size) size))

elab "lateStockEndpoint%" path:str : term => do
  let raw ← readBytes path.getString
  let size := OrdinaryPlan.packedSize
  unless raw.size = 80*size do throwError "incorrect late stock endpoint length"
  let word := fun i => mkRawNatLit (packedWord raw (i*8*size) 0 size)
  let pair := fun a b => mkApp2 (mkConst ``LegendreP2.FiniteSieve.Packed.Pair.mk) a b
  let marked := mkApp4 (mkConst ``FourPairs.mk) (pair (word 0) (word 1)) (pair (word 2) (word 3))
    (pair (word 4) (word 5)) (pair (word 6) (word 7))
  let hard := fun i => mkRawNatLit (packedWord raw (i*8*size) 0 size - LegendreP2.Joint.Packed.biasWord size)
  return mkApp2 (mkConst ``PackedState.mk) (pair (hard 8) (hard 9)) (mkApp (mkConst ``FourPairs.word) marked)

elab "lateStockEq%" label:str : term <= expected => do
  unless expected.isAppOfArity ``Eq 3 && !expected.hasMVar do
    throwError "expected a closed late stock equality"
  let args := expected.getAppArgs
  let proof := mkApp2 (mkConst ``Eq.refl expected.getAppFn.constLevels!) args[0]! args[2]!
  let name ← mkFreshUserName `lateStockReceipt
  let start ← IO.monoNanosNow
  addDecl (.thmDecl {name, levelParams := [], type := expected, value := proof})
  IO.println s!"{label.getString}: {((← IO.monoNanosNow)-start)/1000} microseconds"
  return mkConst name

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
