import FiveSharedRows69To74Data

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

namespace FiveSharedRows69To74
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row69

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row69-head.bin" 3265
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1688016, 3265
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26688

private def rowFee : ℕ → ℕ := fees 26688 4929 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27088 27104 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208126823208 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208126823208 from fiveReceiptSum% 208126823208)

private theorem medium : middleWord rowFee=35752873366 := fiveReceiptSum% 35752873366
private theorem headCost : receiptPart 0 1729 headTerm=91163332741 := fiveMomentPart% 1729, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row69-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26688 rowFee≤529818059989 := by
  have middleCost : middleBudget words 4096 26688 0≤80538365066 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26688 1104≤114236665608 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26688) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26688) (d:=1104) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26688) (a:=1729) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1729+j=4929+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1729+4096+j=7921+j+1104 by omega])
  have bound : (centeredDebit 26688 rowFee:ℝ)≤529818059989 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3265=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8113 stageAt ceilingAt 0 3265=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8113, stageAt, ceilingAt, 3265

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8113
    stageAt ceilingAt 0 3265=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8113
    stageAt ceilingAt 0 3265).symm.trans cached

private theorem checked : checkRowThrough 27088 27104 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=69) (j:=0) (start:=4929) (headCount:=3265) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27088 27104 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27088 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=69) (marks:=529818059989) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row69

namespace Row70

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row70-head.bin" 3281
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1713040, 3281
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26704

private def rowFee : ℕ → ℕ := fees 26704 4945 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27104 27120 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208136187882 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208136187882 from fiveReceiptSum% 208136187882)

private theorem medium : middleWord rowFee=35754754044 := fiveReceiptSum% 35754754044
private theorem headCost : receiptPart 0 1745 headTerm=91710747723 := fiveMomentPart% 1745, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row70-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26704 rowFee≤529932713420 := by
  have middleCost : middleBudget words 4096 26704 16≤80290886045 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26704 1120≤114040137726 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26704) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26704) (d:=1120) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26704) (a:=1745) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1745+j=4929+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1745+4096+j=7921+j+1120 by omega])
  have bound : (centeredDebit 26704 rowFee:ℝ)≤529932713420 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3281=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8097 stageAt ceilingAt 0 3281=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8097, stageAt, ceilingAt, 3281

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8097
    stageAt ceilingAt 0 3281=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8097
    stageAt ceilingAt 0 3281).symm.trans cached

private theorem checked : checkRowThrough 27104 27120 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=70) (j:=1) (start:=4945) (headCount:=3281) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27104 27120 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27104 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=70) (marks:=529932713420) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row70

namespace Row71

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row71-head.bin" 3297
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1738080, 3297
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26720

private def rowFee : ℕ → ℕ := fees 26720 4961 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27120 27136 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208145541362 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208145541362 from fiveReceiptSum% 208145541362)

private theorem medium : middleWord rowFee=35756632465 := fiveReceiptSum% 35756632465
private theorem headCost : receiptPart 0 1761 headTerm=92254703024 := fiveMomentPart% 1761, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row71-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26720 rowFee≤530045749393 := by
  have middleCost : middleBudget words 4096 26720 32≤80044716091 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26720 1136≤113844156451 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26720) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26720) (d:=1136) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26720) (a:=1761) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1761+j=4929+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1761+4096+j=7921+j+1136 by omega])
  have bound : (centeredDebit 26720 rowFee:ℝ)≤530045749393 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3297=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8081 stageAt ceilingAt 0 3297=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8081, stageAt, ceilingAt, 3297

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8081
    stageAt ceilingAt 0 3297=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8081
    stageAt ceilingAt 0 3297).symm.trans cached

private theorem checked : checkRowThrough 27120 27136 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=71) (j:=2) (start:=4961) (headCount:=3297) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27120 27136 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27120 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=71) (marks:=530045749393) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row71

namespace Row72

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row72-head.bin" 3313
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1763136, 3313
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26736

private def rowFee : ℕ → ℕ := fees 26736 4977 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27136 27152 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208154883621 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208154883621 from fiveReceiptSum% 208154883621)

private theorem medium : middleWord rowFee=35758508651 := fiveReceiptSum% 35758508651
private theorem headCost : receiptPart 0 1777 headTerm=92795220594 := fiveMomentPart% 1777, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row72-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26736 rowFee≤530157177395 := by
  have middleCost : middleBudget words 4096 26736 48≤79799844939 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26736 1152≤113648719590 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26736) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26736) (d:=1152) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26736) (a:=1777) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1777+j=4929+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1777+4096+j=7921+j+1152 by omega])
  have bound : (centeredDebit 26736 rowFee:ℝ)≤530157177395 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3313=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8065 stageAt ceilingAt 0 3313=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8065, stageAt, ceilingAt, 3313

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8065
    stageAt ceilingAt 0 3313=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8065
    stageAt ceilingAt 0 3313).symm.trans cached

private theorem checked : checkRowThrough 27136 27152 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=72) (j:=3) (start:=4977) (headCount:=3313) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27136 27152 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27136 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=72) (marks:=530157177395) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row72

namespace Row73

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row73-head.bin" 3329
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1788208, 3329
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26752

private def rowFee : ℕ → ℕ := fees 26752 4993 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27152 27168 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208164214711 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208164214711 from fiveReceiptSum% 208164214711)

private theorem medium : middleWord rowFee=35760382581 := fiveReceiptSum% 35760382581
private theorem headCost : receiptPart 0 1793 headTerm=93332334310 := fiveMomentPart% 1793, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row73-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26752 rowFee≤530267018993 := by
  have middleCost : middleBudget words 4096 26752 64≤79556262433 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26752 1168≤113453824958 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26752) (d:=64) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26752) (d:=1168) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26752) (a:=1793) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1793+j=4929+j+64 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1793+4096+j=7921+j+1168 by omega])
  have bound : (centeredDebit 26752 rowFee:ℝ)≤530267018993 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3329=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8049 stageAt ceilingAt 0 3329=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8049, stageAt, ceilingAt, 3329

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8049
    stageAt ceilingAt 0 3329=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8049
    stageAt ceilingAt 0 3329).symm.trans cached

private theorem checked : checkRowThrough 27152 27168 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=73) (j:=4) (start:=4993) (headCount:=3329) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27152 27168 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27152 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=73) (marks:=530267018993) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row73

namespace Row74

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row74-head.bin" 3345
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1813296, 3345
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26768

private def rowFee : ℕ → ℕ := fees 26768 5009 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27168 27184 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208173534672 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208173534672 from fiveReceiptSum% 208173534672)

private theorem medium : middleWord rowFee=35762254277 := fiveReceiptSum% 35762254277
private theorem headCost : receiptPart 0 1809 headTerm=93866077801 := fiveMomentPart% 1809, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows69To74-receipts/row74-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26768 rowFee≤530375295661 := by
  have middleCost : middleBudget words 4096 26768 80≤79313958525 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26768 1184≤113259470386 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26768) (d:=80) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26768) (d:=1184) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26768) (a:=1809) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1809+j=4929+j+80 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1809+4096+j=7921+j+1184 by omega])
  have bound : (centeredDebit 26768 rowFee:ℝ)≤530375295661 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3345=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8033 stageAt ceilingAt 0 3345=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8033, stageAt, ceilingAt, 3345

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8033
    stageAt ceilingAt 0 3345=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8033
    stageAt ceilingAt 0 3345).symm.trans cached

private theorem checked : checkRowThrough 27168 27184 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=74) (j:=5) (start:=5009) (headCount:=3345) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27168 27184 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27168 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=74) (marks:=530375295661) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row74

end FiveSharedRows69To74

/- Middle receipt SHA-256 fd978c5c093c75dd9b1dd918ddf9be3786a6eef5cf2d4f913944b33bd86bdf58
   Head receipt SHA-256 41341a988174e79d22b0cc47db36480b90dbf16df6668bd3c6860bbd72b71e6e -/
