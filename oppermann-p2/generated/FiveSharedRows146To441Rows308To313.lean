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

namespace Row308

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row308-head.bin" 6393
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7971117, 648
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 648=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6393=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=648) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28556

private def rowFee : ℕ → ℕ := fees 28556 8057 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28968 28972 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209149242192 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209149242192 from fiveReceiptSum% 209149242192)

private theorem medium : middleWord rowFee=35958204082 := fiveReceiptSum% 35958204082

private theorem headCost : receiptPart 0 4857 headTerm=158050454318 := fiveMomentPart% 4857, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row308-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28556 rowFee≤531411728095 := by
  have middleCost : middleBudget words 512 28556 648≤6980736426 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28556 648≤121273091077 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28556) (d:=648) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28556) (d:=648) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28556) (a:=4857) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4857+j=7409+j+648 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4857+512+j=7921+j+648 by omega])
  have bound : (centeredDebit 28556 rowFee:ℝ)≤531411728095 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6233 stageAt ceilingAt) 0 6393=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6233 stageAt ceilingAt), 6393

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6233
    stageAt ceilingAt 0 6393=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6233
    0 6393 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28968 28972 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=308) (j:=162) (start:=8057) (headCount:=6393) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28968 28972 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28968 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=308) (marks:=531411728095) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row308

namespace Row309

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row309-head.bin" 6397
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7998009, 652
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 652=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6397=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=652) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28560

private def rowFee : ℕ → ℕ := fees 28560 8061 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28972 28976 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209151288022 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209151288022 from fiveReceiptSum% 209151288022)

private theorem medium : middleWord rowFee=35958614945 := fiveReceiptSum% 35958614945

private theorem headCost : receiptPart 0 4861 headTerm=158106957004 := fiveMomentPart% 4861, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row309-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28560 rowFee≤531415185601 := by
  have middleCost : middleBudget words 512 28560 652≤6976399355 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28560 652≤121221926275 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28560) (d:=652) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28560) (d:=652) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28560) (a:=4861) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4861+j=7409+j+652 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4861+512+j=7921+j+652 by omega])
  have bound : (centeredDebit 28560 rowFee:ℝ)≤531415185601 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6229 stageAt ceilingAt) 0 6397=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6229 stageAt ceilingAt), 6397

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6229
    stageAt ceilingAt 0 6397=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6229
    0 6397 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28972 28976 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=309) (j:=163) (start:=8061) (headCount:=6397) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28972 28976 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28972 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=309) (marks:=531415185601) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row309

namespace Row310

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row310-head.bin" 6401
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8024905, 656
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 656=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6401=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=656) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28564

private def rowFee : ℕ → ℕ := fees 28564 8065 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28976 28980 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209153333284 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209153333284 from fiveReceiptSum% 209153333284)

private theorem medium : middleWord rowFee=35959025699 := fiveReceiptSum% 35959025699

private theorem headCost : receiptPart 0 4865 headTerm=158163421938 := fiveMomentPart% 4865, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row310-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28564 rowFee≤531418644742 := by
  have middleCost : middleBudget words 512 28564 656≤6972066731 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28564 656≤121170797090 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28564) (d:=656) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28564) (d:=656) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28564) (a:=4865) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4865+j=7409+j+656 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4865+512+j=7921+j+656 by omega])
  have bound : (centeredDebit 28564 rowFee:ℝ)≤531418644742 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6225 stageAt ceilingAt) 0 6401=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6225 stageAt ceilingAt), 6401

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6225
    stageAt ceilingAt 0 6401=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6225
    0 6401 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28976 28980 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=310) (j:=164) (start:=8065) (headCount:=6401) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28976 28980 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28976 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=310) (marks:=531418644742) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row310

namespace Row311

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row311-head.bin" 6405
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8051805, 660
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 660=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6405=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=660) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28568

private def rowFee : ℕ → ℕ := fees 28568 8069 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28980 28984 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209155377972 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209155377972 from fiveReceiptSum% 209155377972)

private theorem medium : middleWord rowFee=35959436324 := fiveReceiptSum% 35959436324

private theorem headCost : receiptPart 0 4869 headTerm=158219848206 := fiveMomentPart% 4869, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row311-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28568 rowFee≤531422104533 := by
  have middleCost : middleBudget words 512 28568 660≤6967738548 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28568 660≤121119703483 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28568) (d:=660) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28568) (d:=660) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28568) (a:=4869) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4869+j=7409+j+660 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4869+512+j=7921+j+660 by omega])
  have bound : (centeredDebit 28568 rowFee:ℝ)≤531422104533 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6221 stageAt ceilingAt) 0 6405=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6221 stageAt ceilingAt), 6405

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6221
    stageAt ceilingAt 0 6405=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6221
    0 6405 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28980 28984 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=311) (j:=165) (start:=8069) (headCount:=6405) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28980 28984 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28980 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=311) (marks:=531422104533) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row311

namespace Row312

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row312-head.bin" 6409
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8078709, 664
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 664=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6409=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=664) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28572

private def rowFee : ℕ → ℕ := fees 28572 8073 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28984 28988 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209157422090 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209157422090 from fiveReceiptSum% 209157422090)

private theorem medium : middleWord rowFee=35959846843 := fiveReceiptSum% 35959846843

private theorem headCost : receiptPart 0 4873 headTerm=158276227286 := fiveMomentPart% 4873, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row312-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28572 rowFee≤531425556438 := by
  have middleCost : middleBudget words 512 28572 664≤6963414799 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28572 664≤121068645420 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28572) (d:=664) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28572) (d:=664) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28572) (a:=4873) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4873+j=7409+j+664 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4873+512+j=7921+j+664 by omega])
  have bound : (centeredDebit 28572 rowFee:ℝ)≤531425556438 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6217 stageAt ceilingAt) 0 6409=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6217 stageAt ceilingAt), 6409

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6217
    stageAt ceilingAt 0 6409=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6217
    0 6409 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28984 28988 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=312) (j:=166) (start:=8073) (headCount:=6409) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28984 28988 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28984 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=312) (marks:=531425556438) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row312

namespace Row313

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row313-head.bin" 6413
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8105617, 668
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 668=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6413=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=668) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28576

private def rowFee : ℕ → ℕ := fees 28576 8077 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28988 28992 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209159465641 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209159465641 from fiveReceiptSum% 209159465641)

private theorem medium : middleWord rowFee=35960257252 := fiveReceiptSum% 35960257252

private theorem headCost : receiptPart 0 4877 headTerm=158332568668 := fiveMomentPart% 4877, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row313-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28576 rowFee≤531429009904 := by
  have middleCost : middleBudget words 512 28576 668≤6959095479 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28576 668≤121017622864 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28576) (d:=668) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28576) (d:=668) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28576) (a:=4877) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4877+j=7409+j+668 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4877+512+j=7921+j+668 by omega])
  have bound : (centeredDebit 28576 rowFee:ℝ)≤531429009904 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6213 stageAt ceilingAt) 0 6413=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6213 stageAt ceilingAt), 6413

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6213
    stageAt ceilingAt 0 6413=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6213
    0 6413 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28988 28992 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=313) (j:=167) (start:=8077) (headCount:=6413) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28988 28992 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28988 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=313) (marks:=531429009904) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row313

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
