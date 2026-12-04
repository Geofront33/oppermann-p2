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

namespace Row320

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row320-head.bin" 6441
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8294085, 696
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 696=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6441=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=696) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28604

private def rowFee : ℕ → ℕ := fees 28604 8105 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29016 29020 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209173754399 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209173754399 from fiveReceiptSum% 209173754399)

private theorem medium : middleWord rowFee=35963126852 := fiveReceiptSum% 35963126852

private theorem headCost : receiptPart 0 4905 headTerm=158725842525 := fiveMomentPart% 4905, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row320-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28604 rowFee≤531453163560 := by
  have middleCost : middleBudget words 512 28604 696≤6928983673 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28604 696≤120661456111 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28604) (d:=696) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28604) (d:=696) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28604) (a:=4905) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4905+j=7409+j+696 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4905+512+j=7921+j+696 by omega])
  have bound : (centeredDebit 28604 rowFee:ℝ)≤531453163560 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6185 stageAt ceilingAt) 0 6441=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6185 stageAt ceilingAt), 6441

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6185
    stageAt ceilingAt 0 6441=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6185
    0 6441 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29016 29020 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=320) (j:=174) (start:=8105) (headCount:=6441) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29016 29020 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29016 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=320) (marks:=531453163560) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row320

namespace Row321

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row321-head.bin" 6445
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8321025, 700
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 700=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6445=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=700) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28608

private def rowFee : ℕ → ℕ := fees 28608 8109 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29020 29024 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209175793380 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209175793380 from fiveReceiptSum% 209175793380)

private theorem medium : middleWord rowFee=35963536345 := fiveReceiptSum% 35963536345

private theorem headCost : receiptPart 0 4909 headTerm=158781863146 := fiveMomentPart% 4909, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row321-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28608 rowFee≤531456608717 := by
  have middleCost : middleBudget words 512 28608 700≤6924699543 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28608 700≤120610716303 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28608) (d:=700) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28608) (d:=700) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28608) (a:=4909) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4909+j=7409+j+700 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4909+512+j=7921+j+700 by omega])
  have bound : (centeredDebit 28608 rowFee:ℝ)≤531456608717 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6181 stageAt ceilingAt) 0 6445=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6181 stageAt ceilingAt), 6445

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6181
    stageAt ceilingAt 0 6445=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6181
    0 6445 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29020 29024 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=321) (j:=175) (start:=8109) (headCount:=6445) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29020 29024 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29020 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=321) (marks:=531456608717) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row321

namespace Row322

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row322-head.bin" 6449
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8347969, 704
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 704=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6449=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=704) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28612

private def rowFee : ℕ → ℕ := fees 28612 8113 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29024 29028 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209177831789 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209177831789 from fiveReceiptSum% 209177831789)

private theorem medium : middleWord rowFee=35963945714 := fiveReceiptSum% 35963945714

private theorem headCost : receiptPart 0 4913 headTerm=158837846491 := fiveMomentPart% 4913, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row322-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28612 rowFee≤531460055454 := by
  have middleCost : middleBudget words 512 28612 704≤6920419784 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28612 704≤120560011676 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28612) (d:=704) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28612) (d:=704) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28612) (a:=4913) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4913+j=7409+j+704 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4913+512+j=7921+j+704 by omega])
  have bound : (centeredDebit 28612 rowFee:ℝ)≤531460055454 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6177 stageAt ceilingAt) 0 6449=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6177 stageAt ceilingAt), 6449

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6177
    stageAt ceilingAt 0 6449=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6177
    0 6449 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29024 29028 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=322) (j:=176) (start:=8113) (headCount:=6449) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29024 29028 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29024 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=322) (marks:=531460055454) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row322

namespace Row323

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row323-head.bin" 6453
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8374917, 708
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 708=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6453=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=708) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28616

private def rowFee : ℕ → ℕ := fees 28616 8117 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29028 29032 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209179869621 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209179869621 from fiveReceiptSum% 209179869621)

private theorem medium : middleWord rowFee=35964354971 := fiveReceiptSum% 35964354971

private theorem headCost : receiptPart 0 4917 headTerm=158893791715 := fiveMomentPart% 4917, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row323-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28616 rowFee≤531463502889 := by
  have middleCost : middleBudget words 512 28616 708≤6916144387 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28616 708≤120509342195 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28616) (d:=708) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28616) (d:=708) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28616) (a:=4917) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4917+j=7409+j+708 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4917+512+j=7921+j+708 by omega])
  have bound : (centeredDebit 28616 rowFee:ℝ)≤531463502889 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6173 stageAt ceilingAt) 0 6453=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6173 stageAt ceilingAt), 6453

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6173
    stageAt ceilingAt 0 6453=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6173
    0 6453 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29028 29032 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=323) (j:=177) (start:=8117) (headCount:=6453) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29028 29032 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29028 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=323) (marks:=531463502889) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row323

namespace Row324

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row324-head.bin" 6457
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8401869, 712
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 712=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6457=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=712) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28620

private def rowFee : ℕ → ℕ := fees 28620 8121 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29032 29036 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209181906870 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209181906870 from fiveReceiptSum% 209181906870)

private theorem medium : middleWord rowFee=35964764106 := fiveReceiptSum% 35964764106

private theorem headCost : receiptPart 0 4921 headTerm=158949690205 := fiveMomentPart% 4921, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row324-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28620 rowFee≤531466942351 := by
  have middleCost : middleBudget words 512 28620 712≤6911873348 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28620 712≤120458707822 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28620) (d:=712) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28620) (d:=712) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28620) (a:=4921) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4921+j=7409+j+712 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4921+512+j=7921+j+712 by omega])
  have bound : (centeredDebit 28620 rowFee:ℝ)≤531466942351 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6169 stageAt ceilingAt) 0 6457=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6169 stageAt ceilingAt), 6457

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6169
    stageAt ceilingAt 0 6457=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6169
    0 6457 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29032 29036 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=324) (j:=178) (start:=8121) (headCount:=6457) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29032 29036 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29032 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=324) (marks:=531466942351) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row324

namespace Row325

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row325-head.bin" 6461
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8428825, 716
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 716=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6461=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=716) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28624

private def rowFee : ℕ → ℕ := fees 28624 8125 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29036 29040 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209183943570 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209183943570 from fiveReceiptSum% 209183943570)

private theorem medium : middleWord rowFee=35965173141 := fiveReceiptSum% 35965173141

private theorem headCost : receiptPart 0 4925 headTerm=159005551484 := fiveMomentPart% 4925, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row325-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28624 rowFee≤531470383379 := by
  have middleCost : middleBudget words 512 28624 716≤6907606660 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28624 716≤120408108524 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28624) (d:=716) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28624) (d:=716) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28624) (a:=4925) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4925+j=7409+j+716 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4925+512+j=7921+j+716 by omega])
  have bound : (centeredDebit 28624 rowFee:ℝ)≤531470383379 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6165 stageAt ceilingAt) 0 6461=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6165 stageAt ceilingAt), 6461

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6165
    stageAt ceilingAt 0 6461=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6165
    0 6461 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29036 29040 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=325) (j:=179) (start:=8125) (headCount:=6461) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29036 29040 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29036 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=325) (marks:=531470383379) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row325

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
