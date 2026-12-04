import FiveSharedRows87To145Data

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

namespace FiveSharedRows87To145
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row135

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row135-head.bin" 6881
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3373920, 6881
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27744

private def rowFee : ℕ → ℕ := fees 27744 8545 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28144 28160 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208721723578 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208721723578 from fiveReceiptSum% 208721723578)

private theorem medium : middleWord rowFee=35872345904 := fiveReceiptSum% 35872345904

private theorem headCost : receiptPart 0 5345 headTerm=164847558457 := fiveMomentPart% 5345, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row135-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27744 rowFee≤530819224025 := by
  have middleCost : middleBudget words 1536 27744 768≤19031782470 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27744 2160≤102345813616 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27744) (d:=768) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27744) (d:=2160) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27744) (a:=5345) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5345+j=7777+j+768 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5345+1536+j=7921+j+2160 by omega])
  have bound : (centeredDebit 27744 rowFee:ℝ)≤530819224025 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6881=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7057 stageAt ceilingAt 0 6881=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7057, stageAt, ceilingAt, 6881

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7057
    stageAt ceilingAt 0 6881=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7057
    stageAt ceilingAt 0 6881).symm.trans cached

private theorem checked : checkRowThrough 28144 28160 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=135) (j:=48) (start:=8545) (headCount:=6881) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28144 28160 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28144 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=135) (marks:=530819224025) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row135

namespace Row136

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row136-head.bin" 6897
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3400000, 6897
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27760

private def rowFee : ℕ → ℕ := fees 27760 8561 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28160 28176 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208730389142 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208730389142 from fiveReceiptSum% 208730389142)

private theorem medium : middleWord rowFee=35874086199 := fiveReceiptSum% 35874086199

private theorem headCost : receiptPart 0 5361 headTerm=165060184694 := fiveMomentPart% 5361, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row136-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27760 rowFee≤530833845750 := by
  have middleCost : middleBudget words 1536 27760 784≤18988036682 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27760 2176≤102181149033 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27760) (d:=784) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27760) (d:=2176) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27760) (a:=5361) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5361+j=7777+j+784 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5361+1536+j=7921+j+2176 by omega])
  have bound : (centeredDebit 27760 rowFee:ℝ)≤530833845750 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6897=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7041 stageAt ceilingAt 0 6897=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7041, stageAt, ceilingAt, 6897

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7041
    stageAt ceilingAt 0 6897=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7041
    stageAt ceilingAt 0 6897).symm.trans cached

private theorem checked : checkRowThrough 28160 28176 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=136) (j:=49) (start:=8561) (headCount:=6897) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28160 28176 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28160 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=136) (marks:=530833845750) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row136

namespace Row137

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row137-head.bin" 6913
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3426096, 6913
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27776

private def rowFee : ℕ → ℕ := fees 27776 8577 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28176 28192 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208739044730 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208739044730 from fiveReceiptSum% 208739044730)

private theorem medium : middleWord rowFee=35875824492 := fiveReceiptSum% 35875824492

private theorem headCost : receiptPart 0 5377 headTerm=165272217786 := fiveMomentPart% 5377, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row137-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27776 rowFee≤530848449947 := by
  have middleCost : middleBudget words 1536 27776 800≤18944454249 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27776 2192≤102016908690 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27776) (d:=800) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27776) (d:=2192) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27776) (a:=5377) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5377+j=7777+j+800 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5377+1536+j=7921+j+2192 by omega])
  have bound : (centeredDebit 27776 rowFee:ℝ)≤530848449947 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6913=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7025 stageAt ceilingAt 0 6913=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7025, stageAt, ceilingAt, 6913

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7025
    stageAt ceilingAt 0 6913=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7025
    stageAt ceilingAt 0 6913).symm.trans cached

private theorem checked : checkRowThrough 28176 28192 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=137) (j:=50) (start:=8577) (headCount:=6913) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28176 28192 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28176 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=137) (marks:=530848449947) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row137

namespace Row138

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row138-head.bin" 6929
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3452208, 6929
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27792

private def rowFee : ℕ → ℕ := fees 27792 8593 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28192 28208 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208747690356 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208747690356 from fiveReceiptSum% 208747690356)

private theorem medium : middleWord rowFee=35877560779 := fiveReceiptSum% 35877560779

private theorem headCost : receiptPart 0 5393 headTerm=165483659978 := fiveMomentPart% 5393, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row138-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27792 rowFee≤530863036464 := by
  have middleCost : middleBudget words 1536 27792 816≤18901034306 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27792 2208≤101853091045 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27792) (d:=816) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27792) (d:=2208) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27792) (a:=5393) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5393+j=7777+j+816 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5393+1536+j=7921+j+2208 by omega])
  have bound : (centeredDebit 27792 rowFee:ℝ)≤530863036464 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6929=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7009 stageAt ceilingAt 0 6929=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7009, stageAt, ceilingAt, 6929

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7009
    stageAt ceilingAt 0 6929=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7009
    stageAt ceilingAt 0 6929).symm.trans cached

private theorem checked : checkRowThrough 28192 28208 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=138) (j:=51) (start:=8593) (headCount:=6929) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28192 28208 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28192 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=138) (marks:=530863036464) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row138

namespace Row139

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row139-head.bin" 6945
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3478336, 6945
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27808

private def rowFee : ℕ → ℕ := fees 27808 8609 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28208 28224 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208756326009 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208756326009 from fiveReceiptSum% 208756326009)

private theorem medium : middleWord rowFee=35879295071 := fiveReceiptSum% 35879295071

private theorem headCost : receiptPart 0 5409 headTerm=165694513761 := fiveMomentPart% 5409, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row139-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27808 rowFee≤530877605396 := by
  have middleCost : middleBudget words 1536 27808 832≤18857775992 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27808 2224≤101689694563 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27808) (d:=832) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27808) (d:=2224) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27808) (a:=5409) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5409+j=7777+j+832 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5409+1536+j=7921+j+2224 by omega])
  have bound : (centeredDebit 27808 rowFee:ℝ)≤530877605396 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6945=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6993 stageAt ceilingAt 0 6945=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6993, stageAt, ceilingAt, 6945

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6993
    stageAt ceilingAt 0 6945=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6993
    stageAt ceilingAt 0 6945).symm.trans cached

private theorem checked : checkRowThrough 28208 28224 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=139) (j:=52) (start:=8609) (headCount:=6945) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28208 28224 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28208 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=139) (marks:=530877605396) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row139

namespace Row140

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row140-head.bin" 6961
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3504480, 6961
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27824

private def rowFee : ℕ → ℕ := fees 27824 8625 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28224 28240 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208764951752 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208764951752 from fiveReceiptSum% 208764951752)

private theorem medium : middleWord rowFee=35881027361 := fiveReceiptSum% 35881027361

private theorem headCost : receiptPart 0 5425 headTerm=165904781566 := fiveMomentPart% 5425, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row140-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27824 rowFee≤530892156852 := by
  have middleCost : middleBudget words 1536 27824 848≤18814678454 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27824 2240≤101526717719 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27824) (d:=848) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27824) (d:=2240) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27824) (a:=5425) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5425+j=7777+j+848 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5425+1536+j=7921+j+2240 by omega])
  have bound : (centeredDebit 27824 rowFee:ℝ)≤530892156852 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6961=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6977 stageAt ceilingAt 0 6961=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6977, stageAt, ceilingAt, 6961

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6977
    stageAt ceilingAt 0 6961=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6977
    stageAt ceilingAt 0 6961).symm.trans cached

private theorem checked : checkRowThrough 28224 28240 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=140) (j:=53) (start:=8625) (headCount:=6961) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28224 28240 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28224 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=140) (marks:=530892156852) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row140

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
