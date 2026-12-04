import FiveSharedRows81To86Data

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

namespace FiveSharedRows81To86
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row81

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row81-head.bin" 3457
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1989360, 3457
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26880

private def rowFee : ℕ → ℕ := fees 26880 5121 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27280 27296 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208238463592 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208238463592 from fiveReceiptSum% 208238463592)

private theorem medium : middleWord rowFee=35775293749 := fiveReceiptSum% 35775293749
private theorem headCost : receiptPart 0 1921 headTerm=97510235389 := fiveMomentPart% 1921, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row81-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26880 rowFee≤530006779213 := by
  have middleCost : middleBudget words 4096 26880 0≤76568856397 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26880 1296≤111913930086 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26880) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26880) (d:=1296) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26880) (a:=1921) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1921+j=5121+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1921+4096+j=7921+j+1296 by omega])
  have bound : (centeredDebit 26880 rowFee:ℝ)≤530006779213 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3457=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7921 stageAt ceilingAt 0 3457=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7921, stageAt, ceilingAt, 3457

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7921
    stageAt ceilingAt 0 3457=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7921
    stageAt ceilingAt 0 3457).symm.trans cached

private theorem checked : checkRowThrough 27280 27296 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=81) (j:=0) (start:=5121) (headCount:=3457) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27280 27296 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27280 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=81) (marks:=530006779213) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row81

namespace Row82

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row82-head.bin" 3473
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2014576, 3473
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26896

private def rowFee : ℕ → ℕ := fees 26896 5137 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27296 27312 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208247695015 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208247695015 from fiveReceiptSum% 208247695015)

private theorem medium : middleWord rowFee=35777147672 := fiveReceiptSum% 35777147672
private theorem headCost : receiptPart 0 1937 headTerm=98018163218 := fiveMomentPart% 1937, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row82-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26896 rowFee≤530106841179 := by
  have middleCost : middleBudget words 4096 26896 16≤76340016059 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26896 1312≤111723819215 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26896) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26896) (d:=1312) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26896) (a:=1937) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1937+j=5121+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1937+4096+j=7921+j+1312 by omega])
  have bound : (centeredDebit 26896 rowFee:ℝ)≤530106841179 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3473=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7905 stageAt ceilingAt 0 3473=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7905, stageAt, ceilingAt, 3473

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7905
    stageAt ceilingAt 0 3473=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7905
    stageAt ceilingAt 0 3473).symm.trans cached

private theorem checked : checkRowThrough 27296 27312 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=82) (j:=1) (start:=5137) (headCount:=3473) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27296 27312 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27296 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=82) (marks:=530106841179) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row82

namespace Row83

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row83-head.bin" 3489
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2039808, 3489
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26912

private def rowFee : ℕ → ℕ := fees 26912 5153 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27312 27328 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208256915476 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208256915476 from fiveReceiptSum% 208256915476)

private theorem medium : middleWord rowFee=35778999390 := fiveReceiptSum% 35778999390
private theorem headCost : receiptPart 0 1953 headTerm=98523015680 := fiveMomentPart% 1953, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row83-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26912 rowFee≤530205508101 := by
  have middleCost : middleBudget words 4096 26912 32≤76112348174 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26912 1328≤111534229381 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26912) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26912) (d:=1328) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26912) (a:=1953) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1953+j=5121+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1953+4096+j=7921+j+1328 by omega])
  have bound : (centeredDebit 26912 rowFee:ℝ)≤530205508101 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3489=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7889 stageAt ceilingAt 0 3489=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7889, stageAt, ceilingAt, 3489

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7889
    stageAt ceilingAt 0 3489=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7889
    stageAt ceilingAt 0 3489).symm.trans cached

private theorem checked : checkRowThrough 27312 27328 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=83) (j:=2) (start:=5153) (headCount:=3489) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27312 27328 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27312 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=83) (marks:=530205508101) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row83

namespace Row84

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row84-head.bin" 3505
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2065056, 3505
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26928

private def rowFee : ℕ → ℕ := fees 26928 5169 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27328 27344 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208266124934 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208266124934 from fiveReceiptSum% 208266124934)

private theorem medium : middleWord rowFee=35780848895 := fiveReceiptSum% 35780848895
private theorem headCost : receiptPart 0 1969 headTerm=99024811075 := fiveMomentPart% 1969, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row84-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26928 rowFee≤530302787292 := by
  have middleCost : middleBudget words 4096 26928 48≤75885843859 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26928 1344≤111345158529 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26928) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26928) (d:=1344) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26928) (a:=1969) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1969+j=5121+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1969+4096+j=7921+j+1344 by omega])
  have bound : (centeredDebit 26928 rowFee:ℝ)≤530302787292 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3505=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7873 stageAt ceilingAt 0 3505=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7873, stageAt, ceilingAt, 3505

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7873
    stageAt ceilingAt 0 3505=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7873
    stageAt ceilingAt 0 3505).symm.trans cached

private theorem checked : checkRowThrough 27328 27344 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=84) (j:=3) (start:=5169) (headCount:=3505) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27328 27344 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27328 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=84) (marks:=530302787292) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row84

namespace Row85

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row85-head.bin" 3521
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2090320, 3521
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26944

private def rowFee : ℕ → ℕ := fees 26944 5185 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27344 27360 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208275323486 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208275323486 from fiveReceiptSum% 208275323486)

private theorem medium : middleWord rowFee=35782696223 := fiveReceiptSum% 35782696223
private theorem headCost : receiptPart 0 1985 headTerm=99523578647 := fiveMomentPart% 1985, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row85-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26944 rowFee≤530398697294 := by
  have middleCost : middleBudget words 4096 26944 64≤75660494325 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26944 1360≤111156604613 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26944) (d:=64) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26944) (d:=1360) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26944) (a:=1985) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1985+j=5121+j+64 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1985+4096+j=7921+j+1360 by omega])
  have bound : (centeredDebit 26944 rowFee:ℝ)≤530398697294 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3521=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7857 stageAt ceilingAt 0 3521=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7857, stageAt, ceilingAt, 3521

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7857
    stageAt ceilingAt 0 3521=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7857
    stageAt ceilingAt 0 3521).symm.trans cached

private theorem checked : checkRowThrough 27344 27360 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=85) (j:=4) (start:=5185) (headCount:=3521) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27344 27360 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27344 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=85) (marks:=530398697294) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row85

namespace Row86

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row86-head.bin" 3537
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2115600, 3537
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26960

private def rowFee : ℕ → ℕ := fees 26960 5201 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27360 27376 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208284511101 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208284511101 from fiveReceiptSum% 208284511101)

private theorem medium : middleWord rowFee=35784541345 := fiveReceiptSum% 35784541345
private theorem headCost : receiptPart 0 2001 headTerm=100019347251 := fiveMomentPart% 2001, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows81To86-receipts/row86-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26960 rowFee≤530493256162 := by
  have middleCost : middleBudget words 4096 26960 80≤75436290868 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26960 1376≤110968565597 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26960) (d:=80) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26960) (d:=1376) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26960) (a:=2001) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+2001+j=5121+j+80 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+2001+4096+j=7921+j+1376 by omega])
  have bound : (centeredDebit 26960 rowFee:ℝ)≤530493256162 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3537=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7841 stageAt ceilingAt 0 3537=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7841, stageAt, ceilingAt, 3537

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7841
    stageAt ceilingAt 0 3537=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7841
    stageAt ceilingAt 0 3537).symm.trans cached

private theorem checked : checkRowThrough 27360 27376 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=86) (j:=5) (start:=5201) (headCount:=3537) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27360 27376 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27360 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=86) (marks:=530493256162) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row86

end FiveSharedRows81To86

/- Middle receipt SHA-256 d46cec385d6731b7d66c0530d359750122c23b05d4397e2ca538d5cccfc60e73
   Head receipt SHA-256 374b47c78afbaf517fcefc616d339a8b3c5cde7f7d905bcfa90867225f8d5285 -/
