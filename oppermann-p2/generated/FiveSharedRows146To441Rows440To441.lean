import FiveSharedRows146To441Data

open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee lowWord lowWordFromBank lowWord_eq_bank middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveSharedRows146To441
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row440

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row440-head.bin" 6921
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11555445, 1176
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1176=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6921=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1176) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29084

private def rowFee : ℕ → ℕ := fees 29084 8585 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29496 29500 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209414426535 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209414426535 from fiveReceiptSum% 209414426535)

private theorem medium : middleWord rowFee=36011460920 := fiveReceiptSum% 36011460920

private theorem headCost : receiptPart 0 5385 headTerm=165175011396 := fiveMomentPart% 5385, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row440-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29084 rowFee≤531859469250 := by
  have middleCost : middleBudget words 512 29084 1176≤6444392241 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29084 1176≤114814178158 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29084) (d:=1176) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29084) (d:=1176) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29084) (a:=5385) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5385+j=7409+j+1176 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5385+512+j=7921+j+1176 by omega])
  have bound : (centeredDebit 29084 rowFee:ℝ)≤531859469250 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5705 stageAt ceilingAt) 0 6921=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5705 stageAt ceilingAt), 6921

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5705
    stageAt ceilingAt 0 6921=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5705
    0 6921 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29496 29500 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=440) (j:=294) (start:=8585) (headCount:=6921) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29496 29500 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29496 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=440) (marks:=531859469250) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row440

namespace Row441

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row441-head.bin" 6925
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11582865, 1180
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1180=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6925=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1180) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29088

private def rowFee : ℕ → ℕ := fees 29088 8589 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29500 29504 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209416398746 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209416398746 from fiveReceiptSum% 209416398746)

private theorem medium : middleWord rowFee=36011857004 := fiveReceiptSum% 36011857004

private theorem headCost : receiptPart 0 5389 headTerm=165226530720 := fiveMomentPart% 5389, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row441-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29088 rowFee≤531862793585 := by
  have middleCost : middleBudget words 512 29088 1180≤6440590149 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29088 1180≤114767416966 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29088) (d:=1180) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29088) (d:=1180) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29088) (a:=5389) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5389+j=7409+j+1180 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5389+512+j=7921+j+1180 by omega])
  have bound : (centeredDebit 29088 rowFee:ℝ)≤531862793585 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5701 stageAt ceilingAt) 0 6925=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5701 stageAt ceilingAt), 6925

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5701
    stageAt ceilingAt 0 6925=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5701
    0 6925 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29500 29504 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=441) (j:=295) (start:=8589) (headCount:=6925) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29500 29504 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29500 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=441) (marks:=531862793585) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row441

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
