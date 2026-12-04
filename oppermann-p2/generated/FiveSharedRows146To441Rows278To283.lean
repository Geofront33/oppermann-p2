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

namespace Row278

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row278-head.bin" 6273
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7166217, 528
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 528=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6273=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=528) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28436

private def rowFee : ℕ → ℕ := fees 28436 7937 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28848 28852 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209087599620 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209087599620 from fiveReceiptSum% 209087599620)

private theorem medium : middleWord rowFee=35945824440 := fiveReceiptSum% 35945824440

private theorem headCost : receiptPart 0 4737 headTerm=156336331924 := fiveMomentPart% 4737, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row278-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28436 rowFee≤531307485682 := by
  have middleCost : middleBudget words 512 28436 528≤7112949595 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28436 528≤122824780103 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28436) (d:=528) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28436) (d:=528) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28436) (a:=4737) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4737+j=7409+j+528 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4737+512+j=7921+j+528 by omega])
  have bound : (centeredDebit 28436 rowFee:ℝ)≤531307485682 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6353 stageAt ceilingAt) 0 6273=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6353 stageAt ceilingAt), 6273

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6353
    stageAt ceilingAt 0 6273=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6353
    0 6273 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28848 28852 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=278) (j:=132) (start:=7937) (headCount:=6273) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28848 28852 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28848 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=278) (marks:=531307485682) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row278

namespace Row279

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row279-head.bin" 6277
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7192989, 532
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 532=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6277=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=532) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28440

private def rowFee : ℕ → ℕ := fees 28440 7941 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28852 28856 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209089662755 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209089662755 from fiveReceiptSum% 209089662755)

private theorem medium : middleWord rowFee=35946238776 := fiveReceiptSum% 35946238776

private theorem headCost : receiptPart 0 4741 headTerm=156394071858 := fiveMomentPart% 4741, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row279-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28440 rowFee≤531310978945 := by
  have middleCost : middleBudget words 512 28440 532≤7108475996 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28440 532≤122772529560 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28440) (d:=532) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28440) (d:=532) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28440) (a:=4741) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4741+j=7409+j+532 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4741+512+j=7921+j+532 by omega])
  have bound : (centeredDebit 28440 rowFee:ℝ)≤531310978945 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6349 stageAt ceilingAt) 0 6277=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6349 stageAt ceilingAt), 6277

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6349
    stageAt ceilingAt 0 6277=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6349
    0 6277 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28852 28856 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=279) (j:=133) (start:=7941) (headCount:=6277) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28852 28856 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28852 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=279) (marks:=531310978945) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row279

namespace Row280

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row280-head.bin" 6281
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7219765, 536
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 536=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6281=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=536) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28444

private def rowFee : ℕ → ℕ := fees 28444 7945 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28856 28860 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209091725300 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209091725300 from fiveReceiptSum% 209091725300)

private theorem medium : middleWord rowFee=35946653003 := fiveReceiptSum% 35946653003

private theorem headCost : receiptPart 0 4745 headTerm=156451762934 := fiveMomentPart% 4745, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row280-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28444 rowFee≤531314464038 := by
  have middleCost : middleBudget words 512 28444 536≤7104007047 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28444 536≤122720315754 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28444) (d:=536) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28444) (d:=536) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28444) (a:=4745) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4745+j=7409+j+536 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4745+512+j=7921+j+536 by omega])
  have bound : (centeredDebit 28444 rowFee:ℝ)≤531314464038 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6345 stageAt ceilingAt) 0 6281=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6345 stageAt ceilingAt), 6281

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6345
    stageAt ceilingAt 0 6281=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6345
    0 6281 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28856 28860 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=280) (j:=134) (start:=7945) (headCount:=6281) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28856 28860 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28856 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=280) (marks:=531314464038) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row280

namespace Row281

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row281-head.bin" 6285
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7246545, 540
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 540=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6285=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=540) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28448

private def rowFee : ℕ → ℕ := fees 28448 7949 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28860 28864 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209093787273 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209093787273 from fiveReceiptSum% 209093787273)

private theorem medium : middleWord rowFee=35947067105 := fiveReceiptSum% 35947067105

private theorem headCost : receiptPart 0 4749 headTerm=156509414938 := fiveMomentPart% 4749, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row281-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28448 rowFee≤531317950702 := by
  have middleCost : middleBudget words 512 28448 540≤7099542740 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28448 540≤122668138646 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28448) (d:=540) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28448) (d:=540) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28448) (a:=4749) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4749+j=7409+j+540 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4749+512+j=7921+j+540 by omega])
  have bound : (centeredDebit 28448 rowFee:ℝ)≤531317950702 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6341 stageAt ceilingAt) 0 6285=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6341 stageAt ceilingAt), 6285

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6341
    stageAt ceilingAt 0 6285=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6341
    0 6285 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28860 28864 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=281) (j:=135) (start:=7949) (headCount:=6285) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28860 28864 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28860 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=281) (marks:=531317950702) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row281

namespace Row282

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row282-head.bin" 6289
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7273329, 544
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 544=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6289=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=544) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28452

private def rowFee : ℕ → ℕ := fees 28452 7953 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28864 28868 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209095848672 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209095848672 from fiveReceiptSum% 209095848672)

private theorem medium : middleWord rowFee=35947481095 := fiveReceiptSum% 35947481095

private theorem headCost : receiptPart 0 4753 headTerm=156567027964 := fiveMomentPart% 4753, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row282-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28452 rowFee≤531321439000 := by
  have middleCost : middleBudget words 512 28452 544≤7095083069 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28452 544≤122615998200 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28452) (d:=544) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28452) (d:=544) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28452) (a:=4753) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4753+j=7409+j+544 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4753+512+j=7921+j+544 by omega])
  have bound : (centeredDebit 28452 rowFee:ℝ)≤531321439000 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6337 stageAt ceilingAt) 0 6289=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6337 stageAt ceilingAt), 6289

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6337
    stageAt ceilingAt 0 6289=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6337
    0 6289 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28864 28868 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=282) (j:=136) (start:=7953) (headCount:=6289) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28864 28868 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28864 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=282) (marks:=531321439000) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row282

namespace Row283

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row283-head.bin" 6293
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7300117, 548
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 548=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6293=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=548) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28456

private def rowFee : ℕ → ℕ := fees 28456 7957 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28868 28872 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209097909479 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209097909479 from fiveReceiptSum% 209097909479)

private theorem medium : middleWord rowFee=35947894966 := fiveReceiptSum% 35947894966

private theorem headCost : receiptPart 0 4757 headTerm=156624601115 := fiveMomentPart% 4757, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row283-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28456 rowFee≤531324927964 := by
  have middleCost : middleBudget words 512 28456 548≤7090628027 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28456 548≤122563894377 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28456) (d:=548) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28456) (d:=548) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28456) (a:=4757) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4757+j=7409+j+548 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4757+512+j=7921+j+548 by omega])
  have bound : (centeredDebit 28456 rowFee:ℝ)≤531324927964 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6333 stageAt ceilingAt) 0 6293=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6333 stageAt ceilingAt), 6293

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6333
    stageAt ceilingAt 0 6293=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6333
    0 6293 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28868 28872 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=283) (j:=137) (start:=7957) (headCount:=6293) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28868 28872 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28868 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=283) (marks:=531324927964) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row283

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
