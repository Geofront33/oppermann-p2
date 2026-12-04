import FiveSharedRows59To62Data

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

namespace FiveSharedRows59To62
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row59

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row59-head.bin" 3105
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1438656, 3105
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26528

private def rowFee : ℕ → ℕ := fees 26528 4769 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26928 26944 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208032555074 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208032555074 from fiveReceiptSum% 208032555074)

private theorem medium : middleWord rowFee=35733941848 := fiveReceiptSum% 35733941848
private theorem headCost : receiptPart 0 1569 headTerm=85490574970 := fiveMomentPart% 1569, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row59-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26528 rowFee≤529658631314 := by
  have middleCost : middleBudget words 4096 26528 0≤84169059909 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26528 944≤116232499513 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26528) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26528) (d:=944) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26528) (a:=1569) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1569+j=4769+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1569+4096+j=7921+j+944 by omega])
  have bound : (centeredDebit 26528 rowFee:ℝ)≤529658631314 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3105=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8273 stageAt ceilingAt 0 3105=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8273, stageAt, ceilingAt, 3105

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8273
    stageAt ceilingAt 0 3105=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8273
    stageAt ceilingAt 0 3105).symm.trans cached

private theorem checked : checkRowThrough 26928 26944 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=59) (j:=0) (start:=4769) (headCount:=3105) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26928 26944 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26928 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=59) (marks:=529658631314) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row59

namespace Row60

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row60-head.bin" 3121
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1463520, 3121
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26544

private def rowFee : ℕ → ℕ := fees 26544 4785 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26944 26960 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208042033036 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208042033036 from fiveReceiptSum% 208042033036)

private theorem medium : middleWord rowFee=35735845269 := fiveReceiptSum% 35735845269
private theorem headCost : receiptPart 0 1585 headTerm=86074704119 := fiveMomentPart% 1585, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row60-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26544 rowFee≤529787105400 := by
  have middleCost : middleBudget words 4096 26544 16≤83904140845 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26544 960≤116030382131 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26544) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26544) (d:=960) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26544) (a:=1585) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1585+j=4769+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1585+4096+j=7921+j+960 by omega])
  have bound : (centeredDebit 26544 rowFee:ℝ)≤529787105400 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3121=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8257 stageAt ceilingAt 0 3121=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8257, stageAt, ceilingAt, 3121

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8257
    stageAt ceilingAt 0 3121=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8257
    stageAt ceilingAt 0 3121).symm.trans cached

private theorem checked : checkRowThrough 26944 26960 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=60) (j:=1) (start:=4785) (headCount:=3121) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26944 26960 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26944 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=60) (marks:=529787105400) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row60

namespace Row61

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row61-head.bin" 3137
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1488400, 3137
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26560

private def rowFee : ℕ → ℕ := fees 26560 4801 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26960 26976 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208051499563 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208051499563 from fiveReceiptSum% 208051499563)

private theorem medium : middleWord rowFee=35737746392 := fiveReceiptSum% 35737746392
private theorem headCost : receiptPart 0 1601 headTerm=86655005286 := fiveMomentPart% 1601, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row61-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26560 rowFee≤529913747590 := by
  have middleCost : middleBudget words 4096 26560 32≤83640662366 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26560 976≤115828833983 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26560) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26560) (d:=976) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26560) (a:=1601) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1601+j=4769+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1601+4096+j=7921+j+976 by omega])
  have bound : (centeredDebit 26560 rowFee:ℝ)≤529913747590 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3137=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8241 stageAt ceilingAt 0 3137=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8241, stageAt, ceilingAt, 3137

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8241
    stageAt ceilingAt 0 3137=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8241
    stageAt ceilingAt 0 3137).symm.trans cached

private theorem checked : checkRowThrough 26960 26976 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=61) (j:=2) (start:=4801) (headCount:=3137) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26960 26976 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26960 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=61) (marks:=529913747590) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row61

namespace Row62

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row62-head.bin" 3153
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1513296, 3153
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26576

private def rowFee : ℕ → ℕ := fees 26576 4817 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26976 26992 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208060954707 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208060954707 from fiveReceiptSum% 208060954707)

private theorem medium : middleWord rowFee=35739645229 := fiveReceiptSum% 35739645229
private theorem headCost : receiptPart 0 1617 headTerm=87231503919 := fiveMomentPart% 1617, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows59To62-receipts/row62-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26576 rowFee≤530038569439 := by
  have middleCost : middleBudget words 4096 26576 48≤83378612833 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26576 992≤115627852751 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26576) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26576) (d:=992) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26576) (a:=1617) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1617+j=4769+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1617+4096+j=7921+j+992 by omega])
  have bound : (centeredDebit 26576 rowFee:ℝ)≤530038569439 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3153=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8225 stageAt ceilingAt 0 3153=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8225, stageAt, ceilingAt, 3153

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8225
    stageAt ceilingAt 0 3153=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8225
    stageAt ceilingAt 0 3153).symm.trans cached

private theorem checked : checkRowThrough 26976 26992 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=62) (j:=3) (start:=4817) (headCount:=3153) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26976 26992 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26976 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=62) (marks:=530038569439) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row62

end FiveSharedRows59To62

/- Middle receipt SHA-256 9204b61d6fbd1651cd38447647b426fb1995f8bc7b6ced393314dc843208a1fb
   Head receipt SHA-256 fd7b85b1533dbb7191fe25d1edfc493fb9713f2f7dbf27a3d650b707014c5847 -/
