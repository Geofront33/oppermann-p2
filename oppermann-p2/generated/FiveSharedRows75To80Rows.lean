import FiveSharedRows75To80Data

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

namespace FiveSharedRows75To80
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row75

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row75-head.bin" 3361
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1838400, 3361
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26784

private def rowFee : ℕ → ℕ := fees 26784 5025 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27184 27200 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208182843475 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208182843475 from fiveReceiptSum% 208182843475)

private theorem medium : middleWord rowFee=35764123733 := fiveReceiptSum% 35764123733
private theorem headCost : receiptPart 0 1825 headTerm=94396280318 := fiveMomentPart% 1825, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row75-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26784 rowFee≤529912770740 := by
  have middleCost : middleBudget words 4096 26784 0≤78503869502 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26784 1200≤113065653712 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26784) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26784) (d:=1200) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26784) (a:=1825) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1825+j=5025+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1825+4096+j=7921+j+1200 by omega])
  have bound : (centeredDebit 26784 rowFee:ℝ)≤529912770740 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3361=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8017 stageAt ceilingAt 0 3361=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8017, stageAt, ceilingAt, 3361

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8017
    stageAt ceilingAt 0 3361=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8017
    stageAt ceilingAt 0 3361).symm.trans cached

private theorem checked : checkRowThrough 27184 27200 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=75) (j:=0) (start:=5025) (headCount:=3361) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27184 27200 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27184 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=75) (marks:=529912770740) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row75

namespace Row76

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row76-head.bin" 3377
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1863520, 3377
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26800

private def rowFee : ℕ → ℕ := fees 26800 5041 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27200 27216 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208192141156 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208192141156 from fiveReceiptSum% 208192141156)

private theorem medium : middleWord rowFee=35765990959 := fiveReceiptSum% 35765990959
private theorem headCost : receiptPart 0 1841 headTerm=94923370362 := fiveMomentPart% 1841, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row76-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26800 rowFee≤530019875152 := by
  have middleCost : middleBudget words 4096 26800 16≤78265999885 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26800 1216≤112872372790 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26800) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26800) (d:=1216) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26800) (a:=1841) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1841+j=5025+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1841+4096+j=7921+j+1216 by omega])
  have bound : (centeredDebit 26800 rowFee:ℝ)≤530019875152 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3377=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8001 stageAt ceilingAt 0 3377=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8001, stageAt, ceilingAt, 3377

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8001
    stageAt ceilingAt 0 3377=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8001
    stageAt ceilingAt 0 3377).symm.trans cached

private theorem checked : checkRowThrough 27200 27216 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=76) (j:=1) (start:=5041) (headCount:=3377) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27200 27216 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27200 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=76) (marks:=530019875152) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row76

namespace Row77

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row77-head.bin" 3393
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1888656, 3393
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26816

private def rowFee : ℕ → ℕ := fees 26816 5057 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27216 27232 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208201427754 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208201427754 from fiveReceiptSum% 208201427754)

private theorem medium : middleWord rowFee=35767855956 := fiveReceiptSum% 35767855956
private theorem headCost : receiptPart 0 1857 headTerm=95447200237 := fiveMomentPart% 1857, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row77-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26816 rowFee≤530125477813 := by
  have middleCost : middleBudget words 4096 26816 32≤78029368383 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26816 1232≤112679625483 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26816) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26816) (d:=1232) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26816) (a:=1857) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1857+j=5025+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1857+4096+j=7921+j+1232 by omega])
  have bound : (centeredDebit 26816 rowFee:ℝ)≤530125477813 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3393=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7985 stageAt ceilingAt 0 3393=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7985, stageAt, ceilingAt, 3393

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7985
    stageAt ceilingAt 0 3393=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7985
    stageAt ceilingAt 0 3393).symm.trans cached

private theorem checked : checkRowThrough 27216 27232 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=77) (j:=2) (start:=5057) (headCount:=3393) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27216 27232 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27216 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=77) (marks:=530125477813) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row77

namespace Row78

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row78-head.bin" 3409
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1913808, 3409
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26832

private def rowFee : ℕ → ℕ := fees 26832 5073 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27232 27248 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208210703280 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208210703280 from fiveReceiptSum% 208210703280)

private theorem medium : middleWord rowFee=35769718728 := fiveReceiptSum% 35769718728
private theorem headCost : receiptPart 0 1873 headTerm=95967789835 := fiveMomentPart% 1873, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row78-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26832 rowFee≤530229586962 := by
  have middleCost : middleBudget words 4096 26832 48≤77793965453 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26832 1248≤112487409666 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26832) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26832) (d:=1248) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26832) (a:=1873) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1873+j=5025+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1873+4096+j=7921+j+1248 by omega])
  have bound : (centeredDebit 26832 rowFee:ℝ)≤530229586962 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3409=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7969 stageAt ceilingAt 0 3409=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7969, stageAt, ceilingAt, 3409

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7969
    stageAt ceilingAt 0 3409=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7969
    stageAt ceilingAt 0 3409).symm.trans cached

private theorem checked : checkRowThrough 27232 27248 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=78) (j:=3) (start:=5073) (headCount:=3409) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27232 27248 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27232 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=78) (marks:=530229586962) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row78

namespace Row79

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row79-head.bin" 3425
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1938976, 3425
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26848

private def rowFee : ℕ → ℕ := fees 26848 5089 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27248 27264 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208219967743 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208219967743 from fiveReceiptSum% 208219967743)

private theorem medium : middleWord rowFee=35771579288 := fiveReceiptSum% 35771579288
private theorem headCost : receiptPart 0 1889 headTerm=96485170654 := fiveMomentPart% 1889, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row79-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26848 rowFee≤530332222566 := by
  have middleCost : middleBudget words 4096 26848 64≤77559781654 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26848 1264≤112295723227 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26848) (d:=64) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26848) (d:=1264) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26848) (a:=1889) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1889+j=5025+j+64 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1889+4096+j=7921+j+1264 by omega])
  have bound : (centeredDebit 26848 rowFee:ℝ)≤530332222566 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3425=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7953 stageAt ceilingAt 0 3425=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7953, stageAt, ceilingAt, 3425

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7953
    stageAt ceilingAt 0 3425=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7953
    stageAt ceilingAt 0 3425).symm.trans cached

private theorem checked : checkRowThrough 27248 27264 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=79) (j:=4) (start:=5089) (headCount:=3425) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27248 27264 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27248 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=79) (marks:=530332222566) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row79

namespace Row80

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row80-head.bin" 3441
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1964160, 3441
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26864

private def rowFee : ℕ → ℕ := fees 26864 5105 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27264 27280 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208229221186 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208229221186 from fiveReceiptSum% 208229221186)

private theorem medium : middleWord rowFee=35773437629 := fiveReceiptSum% 35773437629
private theorem headCost : receiptPart 0 1905 headTerm=96999373797 := fiveMomentPart% 1905, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows75To80-receipts/row80-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26864 rowFee≤530433404320 := by
  have middleCost : middleBudget words 4096 26864 80≤77326807644 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26864 1280≤112104564064 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26864) (d:=80) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26864) (d:=1280) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26864) (a:=1905) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1905+j=5025+j+80 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1905+4096+j=7921+j+1280 by omega])
  have bound : (centeredDebit 26864 rowFee:ℝ)≤530433404320 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3441=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7937 stageAt ceilingAt 0 3441=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7937, stageAt, ceilingAt, 3441

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7937
    stageAt ceilingAt 0 3441=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7937
    stageAt ceilingAt 0 3441).symm.trans cached

private theorem checked : checkRowThrough 27264 27280 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=80) (j:=5) (start:=5105) (headCount:=3441) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27264 27280 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27264 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=80) (marks:=530433404320) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row80

end FiveSharedRows75To80

/- Middle receipt SHA-256 0d8d42fde27d88be514d4983df8dd07909beed496172d37b5b4bbd31cc0d3c2c
   Head receipt SHA-256 433decc610e748b096b5b9e2e8d6b99fad2b8dc1911d09f14c8790eb708d4637 -/
