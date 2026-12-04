import FiveSharedRows47To50Data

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

namespace FiveSharedRows47To50
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row47

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row47-head.bin" 2913
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1141536, 2913
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26336

private def rowFee : ℕ → ℕ := fees 26336 4577 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26736 26752 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207917921384 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207917921384 from fiveReceiptSum% 207917921384)

private theorem medium : middleWord rowFee=35710920479 := fiveReceiptSum% 35710920479
private theorem headCost : receiptPart 0 1377 headTerm=78166707878 := fiveMomentPart% 1377, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row47-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26336 rowFee≤529464680478 := by
  have middleCost : middleBudget words 4096 26336 0≤88965960260 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26336 752≤118703170477 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26336) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26336) (d:=752) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26336) (a:=1377) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1377+j=4577+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1377+4096+j=7921+j+752 by omega])
  have bound : (centeredDebit 26336 rowFee:ℝ)≤529464680478 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2913=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8465 stageAt ceilingAt 0 2913=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8465, stageAt, ceilingAt, 2913

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8465
    stageAt ceilingAt 0 2913=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8465
    stageAt ceilingAt 0 2913).symm.trans cached

private theorem checked : checkRowThrough 26736 26752 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=47) (j:=0) (start:=4577) (headCount:=2913) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26736 26752 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26736 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=47) (marks:=529464680478) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row47

namespace Row48

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row48-head.bin" 2929
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1166208, 2929
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26352

private def rowFee : ℕ → ℕ := fees 26352 4593 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26752 26768 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207927537967 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207927537967 from fiveReceiptSum% 207927537967)

private theorem medium : middleWord rowFee=35712851733 := fiveReceiptSum% 35712851733
private theorem headCost : receiptPart 0 1393 headTerm=78800193054 := fiveMomentPart% 1393, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row48-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26352 rowFee≤529612055228 := by
  have middleCost : middleBudget words 4096 26352 16≤88677435881 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26352 768≤118494036593 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26352) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26352) (d:=768) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26352) (a:=1393) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1393+j=4577+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1393+4096+j=7921+j+768 by omega])
  have bound : (centeredDebit 26352 rowFee:ℝ)≤529612055228 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2929=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8449 stageAt ceilingAt 0 2929=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8449, stageAt, ceilingAt, 2929

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8449
    stageAt ceilingAt 0 2929=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8449
    stageAt ceilingAt 0 2929).symm.trans cached

private theorem checked : checkRowThrough 26752 26768 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=48) (j:=1) (start:=4593) (headCount:=2929) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26752 26768 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26752 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=48) (marks:=529612055228) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row48

namespace Row49

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row49-head.bin" 2945
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1190896, 2945
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26368

private def rowFee : ℕ → ℕ := fees 26368 4609 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26768 26784 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207937142946 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207937142946 from fiveReceiptSum% 207937142946)

private theorem medium : middleWord rowFee=35714780639 := fiveReceiptSum% 35714780639
private theorem headCost : receiptPart 0 1409 headTerm=79429338480 := fiveMomentPart% 1409, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row49-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26368 rowFee≤529757298395 := by
  have middleCost : middleBudget words 4096 26368 32≤88390535522 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26368 784≤118285500808 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26368) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26368) (d:=784) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26368) (a:=1409) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1409+j=4577+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1409+4096+j=7921+j+784 by omega])
  have bound : (centeredDebit 26368 rowFee:ℝ)≤529757298395 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2945=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8433 stageAt ceilingAt 0 2945=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8433, stageAt, ceilingAt, 2945

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8433
    stageAt ceilingAt 0 2945=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8433
    stageAt ceilingAt 0 2945).symm.trans cached

private theorem checked : checkRowThrough 26768 26784 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=49) (j:=2) (start:=4609) (headCount:=2945) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26768 26784 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26768 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=49) (marks:=529757298395) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row49

namespace Row50

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row50-head.bin" 2961
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1215600, 2961
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26384

private def rowFee : ℕ → ℕ := fees 26384 4625 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26784 26800 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207946736199 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207946736199 from fiveReceiptSum% 207946736199)

private theorem medium : middleWord rowFee=35716707223 := fiveReceiptSum% 35716707223
private theorem headCost : receiptPart 0 1425 headTerm=80054172319 := fiveMomentPart% 1425, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows47To50-receipts/row50-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26384 rowFee≤529900421946 := by
  have middleCost : middleBudget words 4096 26384 48≤88105245566 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26384 800≤118077560639 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26384) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26384) (d:=800) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26384) (a:=1425) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1425+j=4577+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1425+4096+j=7921+j+800 by omega])
  have bound : (centeredDebit 26384 rowFee:ℝ)≤529900421946 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2961=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8417 stageAt ceilingAt 0 2961=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8417, stageAt, ceilingAt, 2961

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8417
    stageAt ceilingAt 0 2961=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8417
    stageAt ceilingAt 0 2961).symm.trans cached

private theorem checked : checkRowThrough 26784 26800 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=50) (j:=3) (start:=4625) (headCount:=2961) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26784 26800 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26784 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=50) (marks:=529900421946) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row50

end FiveSharedRows47To50

/- Middle receipt SHA-256 42c7cceac2768d7347b2402a0e36772604e99e20e23d71882df3bb94db508ee5
   Head receipt SHA-256 761ac3da846259f4dff2a7c925e045e6ab15e71c46917f1f017ac3c5e5d348c7 -/
