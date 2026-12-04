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

namespace Row111

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row111-head.bin" 6497
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2752800, 6497
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27360

private def rowFee : ℕ → ℕ := fees 27360 8161 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27760 27776 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208510709475 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208510709475 from fiveReceiptSum% 208510709475)

private theorem medium : middleWord rowFee=35829968265 := fiveReceiptSum% 35829968265

private theorem headCost : receiptPart 0 4961 headTerm=159559966573 := fiveMomentPart% 4961, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row111-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27360 rowFee≤530462893313 := by
  have middleCost : middleBudget words 1536 27360 384≤20133051792 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27360 1776≤106429197208 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27360) (d:=384) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27360) (d:=1776) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27360) (a:=4961) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4961+j=7777+j+384 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4961+1536+j=7921+j+1776 by omega])
  have bound : (centeredDebit 27360 rowFee:ℝ)≤530462893313 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6497=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7441 stageAt ceilingAt 0 6497=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7441, stageAt, ceilingAt, 6497

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7441
    stageAt ceilingAt 0 6497=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7441
    stageAt ceilingAt 0 6497).symm.trans cached

private theorem checked : checkRowThrough 27760 27776 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=111) (j:=24) (start:=8161) (headCount:=6497) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27760 27776 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27760 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=111) (marks:=530462893313) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row111

namespace Row112

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row112-head.bin" 6513
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2778496, 6513
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27376

private def rowFee : ℕ → ℕ := fees 27376 8177 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27776 27792 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208519619904 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208519619904 from fiveReceiptSum% 208519619904)

private theorem medium : middleWord rowFee=35831757732 := fiveReceiptSum% 35831757732

private theorem headCost : receiptPart 0 4977 headTerm=159787599186 := fiveMomentPart% 4977, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row112-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27376 rowFee≤530477951426 := by
  have middleCost : middleBudget words 1536 27376 400≤20085108922 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27376 1792≤106253865682 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27376) (d:=400) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27376) (d:=1792) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27376) (a:=4977) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4977+j=7777+j+400 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4977+1536+j=7921+j+1792 by omega])
  have bound : (centeredDebit 27376 rowFee:ℝ)≤530477951426 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6513=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7425 stageAt ceilingAt 0 6513=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7425, stageAt, ceilingAt, 6513

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7425
    stageAt ceilingAt 0 6513=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7425
    stageAt ceilingAt 0 6513).symm.trans cached

private theorem checked : checkRowThrough 27776 27792 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=112) (j:=25) (start:=8177) (headCount:=6513) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27776 27792 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27776 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=112) (marks:=530477951426) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row112

namespace Row113

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row113-head.bin" 6529
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2804208, 6529
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27392

private def rowFee : ℕ → ℕ := fees 27392 8193 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27792 27808 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208528519959 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208528519959 from fiveReceiptSum% 208528519959)

private theorem medium : middleWord rowFee=35833545105 := fiveReceiptSum% 35833545105

private theorem headCost : receiptPart 0 4993 headTerm=160014575669 := fiveMomentPart% 4993, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row113-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27392 rowFee≤530492990906 := by
  have middleCost : middleBudget words 1536 27392 416≤20037352154 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27392 1808≤106078998019 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27392) (d:=416) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27392) (d:=1808) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27392) (a:=4993) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4993+j=7777+j+416 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4993+1536+j=7921+j+1808 by omega])
  have bound : (centeredDebit 27392 rowFee:ℝ)≤530492990906 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6529=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7409 stageAt ceilingAt 0 6529=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7409, stageAt, ceilingAt, 6529

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7409
    stageAt ceilingAt 0 6529=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7409
    stageAt ceilingAt 0 6529).symm.trans cached

private theorem checked : checkRowThrough 27792 27808 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=113) (j:=26) (start:=8193) (headCount:=6529) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27792 27808 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27792 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=113) (marks:=530492990906) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row113

namespace Row114

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row114-head.bin" 6545
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2829936, 6545
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27408

private def rowFee : ℕ → ℕ := fees 27408 8209 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27808 27824 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208537409615 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208537409615 from fiveReceiptSum% 208537409615)

private theorem medium : middleWord rowFee=35835330397 := fiveReceiptSum% 35835330397

private theorem headCost : receiptPart 0 5009 headTerm=160240898931 := fiveMomentPart% 5009, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row114-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27408 rowFee≤530508011867 := by
  have middleCost : middleBudget words 1536 27408 432≤19989780459 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27408 1824≤105904592465 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27408) (d:=432) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27408) (d:=1824) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27408) (a:=5009) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5009+j=7777+j+432 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5009+1536+j=7921+j+1824 by omega])
  have bound : (centeredDebit 27408 rowFee:ℝ)≤530508011867 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6545=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7393 stageAt ceilingAt 0 6545=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7393, stageAt, ceilingAt, 6545

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7393
    stageAt ceilingAt 0 6545=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7393
    stageAt ceilingAt 0 6545).symm.trans cached

private theorem checked : checkRowThrough 27808 27824 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=114) (j:=27) (start:=8209) (headCount:=6545) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27808 27824 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27808 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=114) (marks:=530508011867) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row114

namespace Row115

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row115-head.bin" 6561
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2855680, 6561
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27424

private def rowFee : ℕ → ℕ := fees 27424 8225 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27824 27840 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208546288871 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208546288871 from fiveReceiptSum% 208546288871)

private theorem medium : middleWord rowFee=35837113610 := fiveReceiptSum% 35837113610

private theorem headCost : receiptPart 0 5025 headTerm=160466571655 := fiveMomentPart% 5025, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row115-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27424 rowFee≤530523014228 := by
  have middleCost : middleBudget words 1536 27424 448≤19942392816 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27424 1840≤105730647276 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27424) (d:=448) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27424) (d:=1840) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27424) (a:=5025) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5025+j=7777+j+448 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5025+1536+j=7921+j+1840 by omega])
  have bound : (centeredDebit 27424 rowFee:ℝ)≤530523014228 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6561=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7377 stageAt ceilingAt 0 6561=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7377, stageAt, ceilingAt, 6561

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7377
    stageAt ceilingAt 0 6561=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7377
    stageAt ceilingAt 0 6561).symm.trans cached

private theorem checked : checkRowThrough 27824 27840 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=115) (j:=28) (start:=8225) (headCount:=6561) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27824 27840 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27824 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=115) (marks:=530523014228) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row115

namespace Row116

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row116-head.bin" 6577
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2881440, 6577
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27440

private def rowFee : ℕ → ℕ := fees 27440 8241 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27840 27856 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208555157793 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208555157793 from fiveReceiptSum% 208555157793)

private theorem medium : middleWord rowFee=35838894739 := fiveReceiptSum% 35838894739

private theorem headCost : receiptPart 0 5041 headTerm=160691596616 := fiveMomentPart% 5041, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row116-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27440 rowFee≤530537998077 := by
  have middleCost : middleBudget words 1536 27440 464≤19895188213 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27440 1856≤105557160716 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27440) (d:=464) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27440) (d:=1856) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27440) (a:=5041) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5041+j=7777+j+464 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5041+1536+j=7921+j+1856 by omega])
  have bound : (centeredDebit 27440 rowFee:ℝ)≤530537998077 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6577=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7361 stageAt ceilingAt 0 6577=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7361, stageAt, ceilingAt, 6577

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7361
    stageAt ceilingAt 0 6577=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7361
    stageAt ceilingAt 0 6577).symm.trans cached

private theorem checked : checkRowThrough 27840 27856 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=116) (j:=29) (start:=8241) (headCount:=6577) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27840 27856 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27840 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=116) (marks:=530537998077) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row116

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
