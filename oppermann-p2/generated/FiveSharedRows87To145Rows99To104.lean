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

namespace Row99

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row99-head.bin" 6305
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2445696, 6305
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27168

private def rowFee : ℕ → ℕ := fees 27168 7969 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27568 27584 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208402965530 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208402965530 from fiveReceiptSum% 208402965530)

private theorem medium : middleWord rowFee=35808330262 := fiveReceiptSum% 35808330262

private theorem headCost : receiptPart 0 4769 headTerm=156776158958 := fiveMomentPart% 4769, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row99-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27168 rowFee≤530280729589 := by
  have middleCost : middleBudget words 1536 27168 192≤20723266858 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27168 1584≤108570007981 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27168) (d:=192) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27168) (d:=1584) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27168) (a:=4769) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4769+j=7777+j+192 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4769+1536+j=7921+j+1584 by omega])
  have bound : (centeredDebit 27168 rowFee:ℝ)≤530280729589 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6305=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7633 stageAt ceilingAt 0 6305=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7633, stageAt, ceilingAt, 6305

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7633
    stageAt ceilingAt 0 6305=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7633
    stageAt ceilingAt 0 6305).symm.trans cached

private theorem checked : checkRowThrough 27568 27584 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=99) (j:=12) (start:=7969) (headCount:=6305) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27568 27584 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27568 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=99) (marks:=530280729589) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row99

namespace Row100

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row100-head.bin" 6321
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2471200, 6321
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27184

private def rowFee : ℕ → ℕ := fees 27184 7985 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27584 27600 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208412002323 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208412002323 from fiveReceiptSum% 208412002323)

private theorem medium : middleWord rowFee=35810145100 := fiveReceiptSum% 35810145100

private theorem headCost : receiptPart 0 4785 headTerm=157011889018 := fiveMomentPart% 4785, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row100-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27184 rowFee≤530296014093 := by
  have middleCost : middleBudget words 1536 27184 208≤20673007769 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27184 1600≤108388969883 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27184) (d:=208) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27184) (d:=1600) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27184) (a:=4785) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4785+j=7777+j+208 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4785+1536+j=7921+j+1600 by omega])
  have bound : (centeredDebit 27184 rowFee:ℝ)≤530296014093 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6321=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7617 stageAt ceilingAt 0 6321=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7617, stageAt, ceilingAt, 6321

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7617
    stageAt ceilingAt 0 6321=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7617
    stageAt ceilingAt 0 6321).symm.trans cached

private theorem checked : checkRowThrough 27584 27600 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=100) (j:=13) (start:=7985) (headCount:=6321) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27584 27600 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27584 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=100) (marks:=530296014093) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row100

namespace Row101

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row101-head.bin" 6337
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2496720, 6337
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27200

private def rowFee : ℕ → ℕ := fees 27200 8001 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27600 27616 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208421028489 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208421028489 from fiveReceiptSum% 208421028489)

private theorem medium : middleWord rowFee=35811957806 := fiveReceiptSum% 35811957806

private theorem headCost : receiptPart 0 4801 headTerm=157246928056 := fiveMomentPart% 4801, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row101-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27200 rowFee≤530311279507 := by
  have middleCost : middleBudget words 1536 27200 224≤20622947725 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27200 1616≤108208417431 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27200) (d:=224) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27200) (d:=1616) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27200) (a:=4801) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4801+j=7777+j+224 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4801+1536+j=7921+j+1616 by omega])
  have bound : (centeredDebit 27200 rowFee:ℝ)≤530311279507 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6337=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7601 stageAt ceilingAt 0 6337=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7601, stageAt, ceilingAt, 6337

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7601
    stageAt ceilingAt 0 6337=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7601
    stageAt ceilingAt 0 6337).symm.trans cached

private theorem checked : checkRowThrough 27600 27616 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=101) (j:=14) (start:=8001) (headCount:=6337) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27600 27616 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27600 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=101) (marks:=530311279507) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row101

namespace Row102

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row102-head.bin" 6353
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2522256, 6353
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27216

private def rowFee : ℕ → ℕ := fees 27216 8017 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27616 27632 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208430044025 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208430044025 from fiveReceiptSum% 208430044025)

private theorem medium : middleWord rowFee=35813768379 := fiveReceiptSum% 35813768379

private theorem headCost : receiptPart 0 4817 headTerm=157481279136 := fiveMomentPart% 4817, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row102-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27216 rowFee≤530326525902 := by
  have middleCost : middleBudget words 1536 27216 240≤20573085605 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27216 1632≤108028348757 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27216) (d:=240) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27216) (d:=1632) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27216) (a:=4817) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4817+j=7777+j+240 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4817+1536+j=7921+j+1632 by omega])
  have bound : (centeredDebit 27216 rowFee:ℝ)≤530326525902 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6353=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7585 stageAt ceilingAt 0 6353=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7585, stageAt, ceilingAt, 6353

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7585
    stageAt ceilingAt 0 6353=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7585
    stageAt ceilingAt 0 6353).symm.trans cached

private theorem checked : checkRowThrough 27616 27632 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=102) (j:=15) (start:=8017) (headCount:=6353) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27616 27632 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27616 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=102) (marks:=530326525902) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row102

namespace Row103

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row103-head.bin" 6369
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2547808, 6369
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27232

private def rowFee : ℕ → ℕ := fees 27232 8033 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27632 27648 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208439048999 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208439048999 from fiveReceiptSum% 208439048999)

private theorem medium : middleWord rowFee=35815576825 := fiveReceiptSum% 35815576825

private theorem headCost : receiptPart 0 4833 headTerm=157714945257 := fiveMomentPart% 4833, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row103-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27232 rowFee≤530341753375 := by
  have middleCost : middleBudget words 1536 27232 256≤20523420292 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27232 1648≤107848762002 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27232) (d:=256) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27232) (d:=1648) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27232) (a:=4833) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4833+j=7777+j+256 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4833+1536+j=7921+j+1648 by omega])
  have bound : (centeredDebit 27232 rowFee:ℝ)≤530341753375 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6369=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7569 stageAt ceilingAt 0 6369=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7569, stageAt, ceilingAt, 6369

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7569
    stageAt ceilingAt 0 6369=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7569
    stageAt ceilingAt 0 6369).symm.trans cached

private theorem checked : checkRowThrough 27632 27648 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=103) (j:=16) (start:=8033) (headCount:=6369) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27632 27648 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27632 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=103) (marks:=530341753375) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row103

namespace Row104

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row104-head.bin" 6385
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2573376, 6385
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27248

private def rowFee : ℕ → ℕ := fees 27248 8049 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27648 27664 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208448043377 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208448043377 from fiveReceiptSum% 208448043377)

private theorem medium : middleWord rowFee=35817383150 := fiveReceiptSum% 35817383150

private theorem headCost : receiptPart 0 4849 headTerm=157947929214 := fiveMomentPart% 4849, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row104-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27248 rowFee≤530356961738 := by
  have middleCost : middleBudget words 1536 27248 272≤20473950681 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27248 1664≤107669655316 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27248) (d:=272) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27248) (d:=1664) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27248) (a:=4849) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4849+j=7777+j+272 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4849+1536+j=7921+j+1664 by omega])
  have bound : (centeredDebit 27248 rowFee:ℝ)≤530356961738 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6385=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7553 stageAt ceilingAt 0 6385=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7553, stageAt, ceilingAt, 6385

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7553
    stageAt ceilingAt 0 6385=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7553
    stageAt ceilingAt 0 6385).symm.trans cached

private theorem checked : checkRowThrough 27648 27664 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=104) (j:=17) (start:=8049) (headCount:=6385) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27648 27664 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27648 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=104) (marks:=530356961738) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row104

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
