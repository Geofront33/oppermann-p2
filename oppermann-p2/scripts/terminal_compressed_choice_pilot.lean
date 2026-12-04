import OppermannP2.HalfTerminalQuadraticStepCheck
import OppermannP2.HalfTerminalQuadraticWordTree
import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! Replay the actual first odd stage using externally selected, kernel-checked offers. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedChoicePilot

open Lean Elab Term LegendreP2 LegendreP2.FiniteSieve
open HardReplay (base physical_hard physical_mark1601)
open Pilot (firstMarked firstMarkedPrimes)
open private readWords from OppermannP2.HalfTerminalFiveFeeWords
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000

private def readPage (start count bytes : ℕ) (kind : String) : TermElabM Expr := do
  let some directory ← IO.getEnv "OPPERMANN_QUADRATIC_CHOICE_INPUT"
    | throwError "missing compressed choice input directory"
  let raw ← IO.FS.readBinFile (System.FilePath.mk directory / s!"odd-{start}-{count}-{kind}.bin")
  unless raw.size=count*bytes do throwError "incorrect compressed choice page length"
  return mkRawNatLit (readWords raw 0 bytes 0 count)

elab "compressedNativeState%" start:num count:num : term => do
  let word ← readPage start.getNat count.getNat 80 "state"
  return mkApp (mkConst ``WordTree.packed) word

elab "compressedNativeCodes%" start:num count:num : term =>
  readPage start.getNat count.getNat 4 "choices"

elab "timeChoiceCheck%" label:str : term <= expected => do
  let start ← IO.monoNanosNow
  let proof ← checkReceiptEquality expected (mkConst ``Bool.true)
  let stop ← IO.monoNanosNow
  logInfo m!"{label.getString} {(stop-start)/1000} microseconds"
  return proof

private noncomputable def seed : TerminalWords := TerminalWords.seed base

noncomputable def expected : TerminalWords := seed.advanceLocal base true Grid.Q 0 0 4 firstMarked

private noncomputable def searched (saved : TerminalWords) (start count : ℕ) : Bool :=
  checkFastStepWindow seed saved base true Grid.Q 0 0 4 firstMarked 1 start count

private noncomputable def directed (saved : TerminalWords) (start count words : ℕ) : Bool :=
  checkChosenStepWindow seed saved base true Grid.Q 0 0 4 firstMarked 1 start count
    (fun i => (words >>> (32*i)) % 2^32)

private theorem accepted {saved : TerminalWords} {start count words : ℕ}
    (valid : directed saved start count words=true) :
    checkStrideWindow expected saved false 1601 1 start count=true :=
  stride_of_chosen_step_check (old:=seed) (g:=firstMarked) valid

def head : TerminalWords := (compressedNativeState% 3974 64).read 3974
def middle : TerminalWords := (compressedNativeState% 20000 64).read 20000
def upper : TerminalWords := (compressedNativeState% 30814 64).read 30814

private theorem headSearch : searched head 3974 64=true := timeChoiceCheck% "3974 search"
private theorem headChoice : directed head 3974 64 (compressedNativeCodes% 3974 64)=true :=
  timeChoiceCheck% "3974 directed"

private theorem middleChoice : directed middle 20000 64 (compressedNativeCodes% 20000 64)=true :=
  timeChoiceCheck% "20000 directed"
private theorem middleSearch : searched middle 20000 64=true := timeChoiceCheck% "20000 search"

private theorem upperSearch : searched upper 30814 64=true := timeChoiceCheck% "30814 search"
private theorem upperChoice : directed upper 30814 64 (compressedNativeCodes% 30814 64)=true :=
  timeChoiceCheck% "30814 directed"

theorem headChecked : checkStrideWindow expected head false 1601 1 3974 64=true := accepted headChoice
theorem middleChecked : checkStrideWindow expected middle false 1601 1 20000 64=true := accepted middleChoice
theorem upperChecked : checkStrideWindow expected upper false 1601 1 30814 64=true := accepted upperChoice

theorem physical_page {n A lo hi start count : ℕ} {saved : TerminalWords} {w : ℕ → ℝ}
    (large : 2^60≤n) (fit : lo≤33536) (scoreBand : InFiniteScore lo hi n)
    (newWeight : ∀ p∈firstMarkedPrimes,w p=(657:ℝ))
    (checked : checkStrideWindow expected saved false 1601 1 start count=true) :
    (selectedFill base saved (fun address : ℕ => start ≤ address ∧ address < start + count) 657).Sound
      Grid.Q n A lo 1601 false (5793:ℕ).primesBelow firstMarkedPrimes w := by
  have prior : ((TerminalWords.seed base).advance base true Grid.Q 0 0 4 firstMarked).Sound
      Grid.Q n A lo firstMarked.score false (5793:ℕ).primesBelow firstMarkedPrimes w :=
    physical_mark1601 (A:=A) large fit scoreBand newWeight
  have physical : expected.Sound Grid.Q n A lo 1601 false (5793:ℕ).primesBelow firstMarkedPrimes w := by
    simpa only [expected,seed,show firstMarked.score=1601 from rfl] using
      TerminalWords.advanceLocal_sound prior
  apply physical.transfer_selected
  · intro address _ live
    simpa only [Nat.one_mul] using covers_of_stride_check checked (i:=address) live.1 live.2
  · intro p hp
    rw [newWeight p hp]
    norm_num
  · intro d s cell
    simpa only [base,Simd.wordTable,Simd.words] using ((physical_hard (A:=A) large fit scoreBand) cell).1

#print axioms headChecked
#print axioms middleChecked
#print axioms upperChecked
#print axioms physical_page

end OppermannP2.HalfTerminalQuadratic.CompressedChoicePilot
