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

namespace Row236

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row236-head.bin" 6105
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6045405, 360
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 360=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6105=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=360) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28268

private def rowFee : ℕ → ℕ := fees 28268 7769 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28680 28684 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209000420761 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209000420761 from fiveReceiptSum% 209000420761)

private theorem medium : middleWord rowFee=35928316377 := fiveReceiptSum% 35928316377

private theorem headCost : receiptPart 0 4569 headTerm=153873098217 := fiveMomentPart% 4569, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row236-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28268 rowFee≤531159958331 := by
  have middleCost : middleBudget words 512 28268 360≤7305133120 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28268 360≤125052989856 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28268) (d:=360) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28268) (d:=360) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28268) (a:=4569) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4569+j=7409+j+360 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4569+512+j=7921+j+360 by omega])
  have bound : (centeredDebit 28268 rowFee:ℝ)≤531159958331 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6521 stageAt ceilingAt) 0 6105=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6521 stageAt ceilingAt), 6105

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6521
    stageAt ceilingAt 0 6105=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6521
    0 6105 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28680 28684 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=236) (j:=90) (start:=7769) (headCount:=6105) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28680 28684 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28680 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=236) (marks:=531159958331) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row236

namespace Row237

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row237-head.bin" 6109
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6072009, 364
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 364=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6109=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=364) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28272

private def rowFee : ℕ → ℕ := fees 28272 7773 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28684 28688 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209002508512 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209002508512 from fiveReceiptSum% 209002508512)

private theorem medium : middleWord rowFee=35928735652 := fiveReceiptSum% 35928735652

private theorem headCost : receiptPart 0 4573 headTerm=153932628316 := fiveMomentPart% 4573, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row237-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28272 rowFee≤531163491459 := by
  have middleCost : middleBudget words 512 28272 364≤7300457799 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28272 364≤124999161180 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28272) (d:=364) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28272) (d:=364) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28272) (a:=4573) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4573+j=7409+j+364 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4573+512+j=7921+j+364 by omega])
  have bound : (centeredDebit 28272 rowFee:ℝ)≤531163491459 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6517 stageAt ceilingAt) 0 6109=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6517 stageAt ceilingAt), 6109

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6517
    stageAt ceilingAt 0 6109=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6517
    0 6109 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28684 28688 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=237) (j:=91) (start:=7773) (headCount:=6109) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28684 28688 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28684 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=237) (marks:=531163491459) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row237

namespace Row238

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row238-head.bin" 6113
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6098617, 368
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 368=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6113=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=368) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28276

private def rowFee : ℕ → ℕ := fees 28276 7777 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28688 28692 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209004595646 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209004595646 from fiveReceiptSum% 209004595646)

private theorem medium : middleWord rowFee=35929154809 := fiveReceiptSum% 35929154809

private theorem headCost : receiptPart 0 4577 headTerm=153992117413 := fiveMomentPart% 4577, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row238-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28276 rowFee≤531167026193 := by
  have middleCost : middleBudget words 512 28276 368≤7295787431 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28276 368≤124945370894 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28276) (d:=368) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28276) (d:=368) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28276) (a:=4577) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4577+j=7409+j+368 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4577+512+j=7921+j+368 by omega])
  have bound : (centeredDebit 28276 rowFee:ℝ)≤531167026193 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6513 stageAt ceilingAt) 0 6113=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6513 stageAt ceilingAt), 6113

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6513
    stageAt ceilingAt 0 6113=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6513
    0 6113 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28688 28692 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=238) (j:=92) (start:=7777) (headCount:=6113) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28688 28692 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28688 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=238) (marks:=531167026193) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row238

namespace Row239

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row239-head.bin" 6117
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6125229, 372
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 372=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6117=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=372) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28280

private def rowFee : ℕ → ℕ := fees 28280 7781 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28692 28696 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209006682173 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209006682173 from fiveReceiptSum% 209006682173)

private theorem medium : middleWord rowFee=35929573843 := fiveReceiptSum% 35929573843

private theorem headCost : receiptPart 0 4581 headTerm=154051564675 := fiveMomentPart% 4581, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row239-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28280 rowFee≤531170561656 := by
  have middleCost : middleBudget words 512 28280 372≤7291122009 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28280 372≤124891618956 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28280) (d:=372) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28280) (d:=372) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28280) (a:=4581) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4581+j=7409+j+372 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4581+512+j=7921+j+372 by omega])
  have bound : (centeredDebit 28280 rowFee:ℝ)≤531170561656 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6509 stageAt ceilingAt) 0 6117=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6509 stageAt ceilingAt), 6117

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6509
    stageAt ceilingAt 0 6117=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6509
    0 6117 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28692 28696 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=239) (j:=93) (start:=7781) (headCount:=6117) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28692 28696 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28692 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=239) (marks:=531170561656) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row239

namespace Row240

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row240-head.bin" 6121
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6151845, 376
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 376=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6121=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=376) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28284

private def rowFee : ℕ → ℕ := fees 28284 7785 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28696 28700 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209008768122 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209008768122 from fiveReceiptSum% 209008768122)

private theorem medium : middleWord rowFee=35929992771 := fiveReceiptSum% 35929992771

private theorem headCost : receiptPart 0 4585 headTerm=154110961261 := fiveMomentPart% 4585, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row240-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28284 rowFee≤531174089007 := by
  have middleCost : middleBudget words 512 28284 376≤7286461526 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28284 376≤124837905327 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28284) (d:=376) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28284) (d:=376) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28284) (a:=4585) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4585+j=7409+j+376 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4585+512+j=7921+j+376 by omega])
  have bound : (centeredDebit 28284 rowFee:ℝ)≤531174089007 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6505 stageAt ceilingAt) 0 6121=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6505 stageAt ceilingAt), 6121

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6505
    stageAt ceilingAt 0 6121=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6505
    0 6121 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28696 28700 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=240) (j:=94) (start:=7785) (headCount:=6121) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28696 28700 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28696 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=240) (marks:=531174089007) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row240

namespace Row241

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row241-head.bin" 6125
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6178465, 380
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 380=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6125=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=380) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28288

private def rowFee : ℕ → ℕ := fees 28288 7789 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28700 28704 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209010853499 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209010853499 from fiveReceiptSum% 209010853499)

private theorem medium : middleWord rowFee=35930411573 := fiveReceiptSum% 35930411573

private theorem headCost : receiptPart 0 4589 headTerm=154170316864 := fiveMomentPart% 4589, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row241-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28288 rowFee≤531177617874 := by
  have middleCost : middleBudget words 512 28288 380≤7281805972 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28288 380≤124784229966 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28288) (d:=380) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28288) (d:=380) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28288) (a:=4589) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4589+j=7409+j+380 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4589+512+j=7921+j+380 by omega])
  have bound : (centeredDebit 28288 rowFee:ℝ)≤531177617874 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6501 stageAt ceilingAt) 0 6125=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6501 stageAt ceilingAt), 6125

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6501
    stageAt ceilingAt 0 6125=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6501
    0 6125 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28700 28704 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=241) (j:=95) (start:=7789) (headCount:=6125) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28700 28704 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28700 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=241) (marks:=531177617874) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row241

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
