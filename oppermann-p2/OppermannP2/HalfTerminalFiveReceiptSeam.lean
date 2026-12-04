import OppermannP2.HalfTerminalFiveReceiptArithmetic
import OppermannP2.HalfTerminalFiveLimitsRead

namespace OppermannP2.HalfTerminalFive

open HalfTerminalQuadratic (lowWord lowWordFromBank lowWord_eq_bank middleWord centeredSuffix)

set_option Elab.async false
set_option maxRecDepth 90000
set_option exponentiation.threshold 200000000
set_option maxHeartbeats 450000

attribute [local irreducible] centeredDebit

namespace Receipt37

def fees : FeeBlocks :=
  fiveFeeBlocks% "data/handoff-2026-12-03/five/receipt-arithmetic/row37-fees.bin" 24512

private def stageTape : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 895696, 24512

def stages (k : ℕ) : ℕ := StageCap.digit stageTape (k-1664)

private theorem low : lowWord (fun k => if k<1664 then 0 else fees.fee k)=207821108697 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else fees.fee k)=207821108697 from
      fiveReceiptSum% 207821108697)

private theorem middle : middleWord fees.fee=35691478089 := fiveReceiptSum% 35691478089

private theorem high : centeredSuffix 22976 fees.fee=285775744560 :=
  centeredSuffixReplay% 37, 22976, fees.fee,
    "data/handoff-2026-12-03/five/receipt-arithmetic/row37-chunks.txt"

theorem debit : centeredDebit (rowRight 37-416) fees.fee=centeredRowCost 37 := by
  calc
    _ = 207821108697+35691478089+285775744560 :=
      centeredDebit_of_components (height:=rowRight 37-416) (fee:=fees.fee) low middle high
    _ = centeredRowCost 37 := fiveReceiptSum% 529288331346

private theorem capped : StageCap.check 24512 2245 stageTape=true := fiveReceiptTrue%

theorem stage_bound {k : ℕ} (_active : 1664≤k) (below : k<rowRight 37-416) : stages k≤2245 := by
  have before : k<26176 := below
  exact StageCap.digit_le_of_check (by decide) capped (by omega)

theorem largest_stage_used : stages 7189=2245 := by decide +kernel

private theorem eligible : checkEarlyEligibility 2245 stages=true := fiveReceiptTrue%

theorem checked_of_limits {limits : ℕ → Limits}
    (receipt : ∀ k, 1664≤k → k<rowRight 37-416 →
      (limits (stages k)).read 16 (referenceAddress (rowLeft 37) k) ≤
        ((fees.fee k*(rowRight 37-416):ℕ):ℤ)) :
    checkRowThrough (rowLeft 37) (rowRight 37) 2245 fees.fee stages limits=true :=
  checkRowThrough_of_receipts (by decide) (by decide) eligible
    (fun _ lo hi => stage_bound lo hi) receipt

def caps0 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/0.bin"
def caps2245 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2245.bin"

theorem first_observation : stages 1664=0 ∧
    caps0.read 16 (referenceAddress (rowLeft 37) 1664) ≤
      ((fees.fee 1664*(rowRight 37-416):ℕ):ℤ) := by decide +kernel

theorem limiting_observation : stages 7189=2245 ∧
    caps2245.read 16 (referenceAddress (rowLeft 37) 7189) ≤
      ((fees.fee 7189*(rowRight 37-416):ℕ):ℤ) := by decide +kernel

#print axioms debit
#print axioms stage_bound
#print axioms largest_stage_used
#print axioms checked_of_limits
#print axioms first_observation
#print axioms limiting_observation

end Receipt37

namespace Receipt38

def fees : FeeBlocks :=
  fiveFeeBlocks% "data/handoff-2026-12-03/five/receipt-arithmetic/row38-fees.bin" 24528

private def stageTape : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 920208, 24528

def stages (k : ℕ) : ℕ := StageCap.digit stageTape (k-1664)

private theorem low : lowWord (fun k => if k<1664 then 0 else fees.fee k)=207830843187 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else fees.fee k)=207830843187 from
      fiveReceiptSum% 207830843187)

private theorem middle : middleWord fees.fee=35693433011 := fiveReceiptSum% 35693433011

private theorem high : centeredSuffix 22992 fees.fee=285780610323 :=
  centeredSuffixReplay% 38, 22992, fees.fee,
    "data/handoff-2026-12-03/five/receipt-arithmetic/row38-chunks.txt"

theorem debit : centeredDebit (rowRight 38-416) fees.fee=centeredRowCost 38 := by
  calc
    _ = 207830843187+35693433011+285780610323 :=
      centeredDebit_of_components (height:=rowRight 38-416) (fee:=fees.fee) low middle high
    _ = centeredRowCost 38 := fiveReceiptSum% 529304886521

private theorem capped : StageCap.check 24528 2246 stageTape=true := fiveReceiptTrue%

theorem stage_bound {k : ℕ} (_active : 1664≤k) (below : k<rowRight 38-416) : stages k≤2246 := by
  have before : k<26192 := below
  exact StageCap.digit_le_of_check (by decide) capped (by omega)

theorem largest_stage_used : stages 7193=2246 := by decide +kernel

private theorem eligible : checkEarlyEligibility 2246 stages=true := fiveReceiptTrue%

theorem checked_of_limits {limits : ℕ → Limits}
    (receipt : ∀ k, 1664≤k → k<rowRight 38-416 →
      (limits (stages k)).read 16 (referenceAddress (rowLeft 38) k) ≤
        ((fees.fee k*(rowRight 38-416):ℕ):ℤ)) :
    checkRowThrough (rowLeft 38) (rowRight 38) 2246 fees.fee stages limits=true :=
  checkRowThrough_of_receipts (by decide) (by decide) eligible
    (fun _ lo hi => stage_bound lo hi) receipt

#print axioms debit
#print axioms stage_bound
#print axioms largest_stage_used
#print axioms checked_of_limits

end Receipt38

end OppermannP2.HalfTerminalFive
