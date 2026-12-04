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

namespace Row206

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row206-head.bin" 5985
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5249145, 240
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 240=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5985=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=240) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28148

private def rowFee : ℕ → ℕ := fees 28148 7649 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28560 28564 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208937513044 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208937513044 from fiveReceiptSum% 208937513044)

private theorem medium : middleWord rowFee=35915682666 := fiveReceiptSum% 35915682666

private theorem headCost : receiptPart 0 4449 headTerm=152066536474 := fiveMomentPart% 4449, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row206-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28148 rowFee≤531053370815 := by
  have middleCost : middleBudget words 512 28148 240≤7447733981 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28148 240≤126685904650 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28148) (d:=240) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28148) (d:=240) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28148) (a:=4449) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4449+j=7409+j+240 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4449+512+j=7921+j+240 by omega])
  have bound : (centeredDebit 28148 rowFee:ℝ)≤531053370815 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6641 stageAt ceilingAt) 0 5985=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6641 stageAt ceilingAt), 5985

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6641
    stageAt ceilingAt 0 5985=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6641
    0 5985 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28560 28564 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=206) (j:=60) (start:=7649) (headCount:=5985) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28560 28564 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28560 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=206) (marks:=531053370815) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row206

namespace Row207

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row207-head.bin" 5989
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5275629, 244
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 244=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5989=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=244) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28152

private def rowFee : ℕ → ℕ := fees 28152 7653 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28564 28568 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208939618583 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208939618583 from fiveReceiptSum% 208939618583)

private theorem medium : middleWord rowFee=35916105525 := fiveReceiptSum% 35916105525

private theorem headCost : receiptPart 0 4453 headTerm=152127429127 := fiveMomentPart% 4453, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row207-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28152 rowFee≤531056964872 := by
  have middleCost : middleBudget words 512 28152 244≤7442906486 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28152 244≤126630905151 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28152) (d:=244) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28152) (d:=244) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28152) (a:=4453) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4453+j=7409+j+244 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4453+512+j=7921+j+244 by omega])
  have bound : (centeredDebit 28152 rowFee:ℝ)≤531056964872 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6637 stageAt ceilingAt) 0 5989=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6637 stageAt ceilingAt), 5989

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6637
    stageAt ceilingAt 0 5989=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6637
    0 5989 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28564 28568 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=207) (j:=61) (start:=7653) (headCount:=5989) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28564 28568 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28564 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=207) (marks:=531056964872) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row207

namespace Row208

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row208-head.bin" 5993
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5302117, 248
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 248=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5993=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=248) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28156

private def rowFee : ℕ → ℕ := fees 28156 7657 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28568 28572 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208941723564 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208941723564 from fiveReceiptSum% 208941723564)

private theorem medium : middleWord rowFee=35916528261 := fiveReceiptSum% 35916528261

private theorem headCost : receiptPart 0 4457 headTerm=152188268584 := fiveMomentPart% 4457, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row208-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28156 rowFee≤531060549871 := by
  have middleCost : middleBudget words 512 28156 248≤7438084176 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28156 248≤126575945286 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28156) (d:=248) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28156) (d:=248) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28156) (a:=4457) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4457+j=7409+j+248 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4457+512+j=7921+j+248 by omega])
  have bound : (centeredDebit 28156 rowFee:ℝ)≤531060549871 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6633 stageAt ceilingAt) 0 5993=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6633 stageAt ceilingAt), 5993

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6633
    stageAt ceilingAt 0 5993=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6633
    0 5993 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28568 28572 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=208) (j:=62) (start:=7657) (headCount:=5993) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28568 28572 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28568 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=208) (marks:=531060549871) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row208

namespace Row209

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row209-head.bin" 5997
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5328609, 252
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 252=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5997=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=252) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28160

private def rowFee : ℕ → ℕ := fees 28160 7661 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28572 28576 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208943827946 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208943827946 from fiveReceiptSum% 208943827946)

private theorem medium : middleWord rowFee=35916950887 := fiveReceiptSum% 35916950887

private theorem headCost : receiptPart 0 4461 headTerm=152249054810 := fiveMomentPart% 4461, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row209-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28160 rowFee≤531064125699 := by
  have middleCost : middleBudget words 512 28160 252≤7433267045 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28160 252≤126521025011 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28160) (d:=252) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28160) (d:=252) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28160) (a:=4461) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4461+j=7409+j+252 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4461+512+j=7921+j+252 by omega])
  have bound : (centeredDebit 28160 rowFee:ℝ)≤531064125699 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6629 stageAt ceilingAt) 0 5997=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6629 stageAt ceilingAt), 5997

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6629
    stageAt ceilingAt 0 5997=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6629
    0 5997 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28572 28576 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=209) (j:=63) (start:=7661) (headCount:=5997) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28572 28576 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28572 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=209) (marks:=531064125699) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row209

namespace Row210

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row210-head.bin" 6001
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5355105, 256
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 256=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6001=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=256) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28164

private def rowFee : ℕ → ℕ := fees 28164 7665 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28576 28580 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208945931698 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208945931698 from fiveReceiptSum% 208945931698)

private theorem medium : middleWord rowFee=35917373380 := fiveReceiptSum% 35917373380

private theorem headCost : receiptPart 0 4465 headTerm=152309788057 := fiveMomentPart% 4465, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row210-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28164 rowFee≤531067692504 := by
  have middleCost : middleBudget words 512 28164 256≤7428455084 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28164 256≤126466144285 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28164) (d:=256) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28164) (d:=256) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28164) (a:=4465) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4465+j=7409+j+256 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4465+512+j=7921+j+256 by omega])
  have bound : (centeredDebit 28164 rowFee:ℝ)≤531067692504 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6625 stageAt ceilingAt) 0 6001=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6625 stageAt ceilingAt), 6001

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6625
    stageAt ceilingAt 0 6001=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6625
    0 6001 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28576 28580 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=210) (j:=64) (start:=7665) (headCount:=6001) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28576 28580 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28576 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=210) (marks:=531067692504) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row210

namespace Row211

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row211-head.bin" 6005
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5381605, 260
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 260=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6005=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=260) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28168

private def rowFee : ℕ → ℕ := fees 28168 7669 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28580 28584 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208948034855 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208948034855 from fiveReceiptSum% 208948034855)

private theorem medium : middleWord rowFee=35917795759 := fiveReceiptSum% 35917795759

private theorem headCost : receiptPart 0 4469 headTerm=152370476017 := fiveMomentPart% 4469, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row211-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28168 rowFee≤531071257981 := by
  have middleCost : middleBudget words 512 28168 260≤7423648285 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28168 260≤126411303065 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28168) (d:=260) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28168) (d:=260) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28168) (a:=4469) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4469+j=7409+j+260 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4469+512+j=7921+j+260 by omega])
  have bound : (centeredDebit 28168 rowFee:ℝ)≤531071257981 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6621 stageAt ceilingAt) 0 6005=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6621 stageAt ceilingAt), 6005

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6621
    stageAt ceilingAt 0 6005=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6621
    0 6005 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28580 28584 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=211) (j:=65) (start:=7669) (headCount:=6005) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28580 28584 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28580 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=211) (marks:=531071257981) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row211

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
