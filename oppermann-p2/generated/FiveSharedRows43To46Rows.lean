import FiveSharedRows43To46Data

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

namespace FiveSharedRows43To46
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row43

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-middle-batch43/row43-head.bin" 2849
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1043008, 2849
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26272

private def rowFee : ℕ → ℕ := fees 26272 4513 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26672 26688 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207879337817 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207879337817 from fiveReceiptSum% 207879337817)

private theorem medium : middleWord rowFee=35703171929 := fiveReceiptSum% 35703171929
private theorem headCost : receiptPart 0 1313 headTerm=75588385993 := fiveMomentPart% 1313, headTerm, "generated-inputs/oppermann-five-middle-batch43/row43-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26272 rowFee≤529399383573 := by
  have middleCost : middleBudget words 4096 26272 0≤90682750749 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26272 688≤119545737085 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26272) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26272) (d:=688) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26272) (a:=1313) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1313+j=4513+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1313+4096+j=7921+j+688 by omega])
  have bound : (centeredDebit 26272 rowFee:ℝ)≤529399383573 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2849=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8529 stageAt ceilingAt 0 2849=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8529, stageAt, ceilingAt, 2849

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8529
    stageAt ceilingAt 0 2849=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8529
    stageAt ceilingAt 0 2849).symm.trans cached

private theorem checked : checkRowThrough 26672 26688 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=43) (j:=0) (start:=4513) (headCount:=2849) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26672 26688 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26672 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=43) (marks:=529399383573) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row43

namespace Row44

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-middle-batch43/row44-head.bin" 2865
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1067616, 2865
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26288

private def rowFee : ℕ → ℕ := fees 26288 4529 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26688 26704 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207889001305 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207889001305 from fiveReceiptSum% 207889001305)

private theorem medium : middleWord rowFee=35705112601 := fiveReceiptSum% 35705112601
private theorem headCost : receiptPart 0 1329 headTerm=76239765898 := fiveMomentPart% 1329, headTerm, "generated-inputs/oppermann-five-middle-batch43/row44-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26288 rowFee≤529553690149 := by
  have middleCost : middleBudget words 4096 26288 16≤90385624619 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26288 704≤119334185726 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26288) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26288) (d:=704) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26288) (a:=1329) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1329+j=4513+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1329+4096+j=7921+j+704 by omega])
  have bound : (centeredDebit 26288 rowFee:ℝ)≤529553690149 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2865=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8513 stageAt ceilingAt 0 2865=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8513, stageAt, ceilingAt, 2865

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8513
    stageAt ceilingAt 0 2865=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8513
    stageAt ceilingAt 0 2865).symm.trans cached

private theorem checked : checkRowThrough 26688 26704 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=44) (j:=1) (start:=4529) (headCount:=2865) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26688 26704 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26688 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=44) (marks:=529553690149) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row44

namespace Row45

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-middle-batch43/row45-head.bin" 2881
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1092240, 2881
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26304

private def rowFee : ℕ → ℕ := fees 26304 4545 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26704 26720 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207898653055 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207898653055 from fiveReceiptSum% 207898653055)

private theorem medium : middleWord rowFee=35707050914 := fiveReceiptSum% 35707050914
private theorem headCost : receiptPart 0 1345 headTerm=76886615632 := fiveMomentPart% 1345, headTerm, "generated-inputs/oppermann-five-middle-batch43/row45-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26304 rowFee≤529705752979 := by
  have middleCost : middleBudget words 4096 26304 32≤90090190850 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26304 720≤119123242528 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26304) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26304) (d:=720) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26304) (a:=1345) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1345+j=4513+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1345+4096+j=7921+j+720 by omega])
  have bound : (centeredDebit 26304 rowFee:ℝ)≤529705752979 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2881=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8497 stageAt ceilingAt 0 2881=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8497, stageAt, ceilingAt, 2881

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8497
    stageAt ceilingAt 0 2881=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8497
    stageAt ceilingAt 0 2881).symm.trans cached

private theorem checked : checkRowThrough 26704 26720 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=45) (j:=2) (start:=4545) (headCount:=2881) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26704 26720 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26704 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=45) (marks:=529705752979) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row45

namespace Row46

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-middle-batch43/row46-head.bin" 2897
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1116880, 2897
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26320

private def rowFee : ℕ → ℕ := fees 26320 4561 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26720 26736 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207908293062 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207908293062 from fiveReceiptSum% 207908293062)

private theorem medium : middleWord rowFee=35708986873 := fiveReceiptSum% 35708986873
private theorem headCost : receiptPart 0 1361 headTerm=77528967871 := fiveMomentPart% 1361, headTerm, "generated-inputs/oppermann-five-middle-batch43/row46-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26320 rowFee≤529855587827 := by
  have middleCost : middleBudget words 4096 26320 48≤89796435069 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26320 736≤118912904952 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26320) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26320) (d:=736) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26320) (a:=1361) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1361+j=4513+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1361+4096+j=7921+j+736 by omega])
  have bound : (centeredDebit 26320 rowFee:ℝ)≤529855587827 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2897=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8481 stageAt ceilingAt 0 2897=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8481, stageAt, ceilingAt, 2897

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8481
    stageAt ceilingAt 0 2897=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8481
    stageAt ceilingAt 0 2897).symm.trans cached

private theorem checked : checkRowThrough 26720 26736 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=46) (j:=3) (start:=4561) (headCount:=2897) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26720 26736 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26720 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=46) (marks:=529855587827) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row46

end FiveSharedRows43To46
