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

namespace Row93

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row93-head.bin" 6209
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2293008, 6209
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27072

private def rowFee : ℕ → ℕ := fees 27072 7873 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27472 27488 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208348520430 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208348520430 from fiveReceiptSum% 208348520430)

private theorem medium : middleWord rowFee=35797396179 := fiveReceiptSum% 35797396179

private theorem headCost : receiptPart 0 4673 headTerm=155347097596 := fiveMomentPart% 4673, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row93-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27072 rowFee≤530188620565 := by
  have middleCost : middleBudget words 1536 27072 96≤21029065322 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27072 1488≤109666541038 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27072) (d:=96) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27072) (d:=1488) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27072) (a:=4673) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4673+j=7777+j+96 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4673+1536+j=7921+j+1488 by omega])
  have bound : (centeredDebit 27072 rowFee:ℝ)≤530188620565 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6209=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7729 stageAt ceilingAt 0 6209=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7729, stageAt, ceilingAt, 6209

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7729
    stageAt ceilingAt 0 6209=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7729
    stageAt ceilingAt 0 6209).symm.trans cached

private theorem checked : checkRowThrough 27472 27488 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=93) (j:=6) (start:=7873) (headCount:=6209) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27472 27488 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27472 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=93) (marks:=530188620565) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row93

namespace Row94

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row94-head.bin" 6225
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2318416, 6225
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27088

private def rowFee : ℕ → ℕ := fees 27088 7889 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27488 27504 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208357621421 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208357621421 from fiveReceiptSum% 208357621421)

private theorem medium : middleWord rowFee=35799223900 := fiveReceiptSum% 35799223900

private theorem headCost : receiptPart 0 4689 headTerm=155587037663 := fiveMomentPart% 4689, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row94-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27088 rowFee≤530204020143 := by
  have middleCost : middleBudget words 1536 27088 112≤20977587896 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27088 1504≤109482549263 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27088) (d:=112) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27088) (d:=1504) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27088) (a:=4689) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4689+j=7777+j+112 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4689+1536+j=7921+j+1504 by omega])
  have bound : (centeredDebit 27088 rowFee:ℝ)≤530204020143 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6225=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7713 stageAt ceilingAt 0 6225=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7713, stageAt, ceilingAt, 6225

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7713
    stageAt ceilingAt 0 6225=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7713
    stageAt ceilingAt 0 6225).symm.trans cached

private theorem checked : checkRowThrough 27488 27504 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=94) (j:=7) (start:=7889) (headCount:=6225) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27488 27504 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27488 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=94) (marks:=530204020143) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row94

namespace Row95

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row95-head.bin" 6241
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2343840, 6241
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27104

private def rowFee : ℕ → ℕ := fees 27104 7905 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27504 27520 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208366711655 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208366711655 from fiveReceiptSum% 208366711655)

private theorem medium : middleWord rowFee=35801049479 := fiveReceiptSum% 35801049479

private theorem headCost : receiptPart 0 4705 headTerm=155826268241 := fiveMomentPart% 4705, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row95-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27104 rowFee≤530219400363 := by
  have middleCost : middleBudget words 1536 27104 128≤20926316433 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27104 1520≤109299054555 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27104) (d:=128) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27104) (d:=1520) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27104) (a:=4705) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4705+j=7777+j+128 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4705+1536+j=7921+j+1520 by omega])
  have bound : (centeredDebit 27104 rowFee:ℝ)≤530219400363 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6241=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7697 stageAt ceilingAt 0 6241=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7697, stageAt, ceilingAt, 6241

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7697
    stageAt ceilingAt 0 6241=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7697
    stageAt ceilingAt 0 6241).symm.trans cached

private theorem checked : checkRowThrough 27504 27520 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=95) (j:=8) (start:=7905) (headCount:=6241) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27504 27520 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27504 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=95) (marks:=530219400363) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row95

namespace Row96

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row96-head.bin" 6257
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2369280, 6257
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27120

private def rowFee : ℕ → ℕ := fees 27120 7921 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27520 27536 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208375791164 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208375791164 from fiveReceiptSum% 208375791164)

private theorem medium : middleWord rowFee=35802872898 := fiveReceiptSum% 35802872898

private theorem headCost : receiptPart 0 4721 headTerm=156064792640 := fiveMomentPart% 4721, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row96-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27120 rowFee≤530234761449 := by
  have middleCost : middleBudget words 1536 27120 144≤20875249760 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27120 1536≤109116054987 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27120) (d:=144) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27120) (d:=1536) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27120) (a:=4721) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4721+j=7777+j+144 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4721+1536+j=7921+j+1536 by omega])
  have bound : (centeredDebit 27120 rowFee:ℝ)≤530234761449 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6257=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7681 stageAt ceilingAt 0 6257=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7681, stageAt, ceilingAt, 6257

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7681
    stageAt ceilingAt 0 6257=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7681
    stageAt ceilingAt 0 6257).symm.trans cached

private theorem checked : checkRowThrough 27520 27536 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=96) (j:=9) (start:=7921) (headCount:=6257) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27520 27536 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27520 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=96) (marks:=530234761449) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row96

namespace Row97

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row97-head.bin" 6273
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2394736, 6273
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27136

private def rowFee : ℕ → ℕ := fees 27136 7937 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27536 27552 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208384859967 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208384859967 from fiveReceiptSum% 208384859967)

private theorem medium : middleWord rowFee=35804694162 := fiveReceiptSum% 35804694162

private theorem headCost : receiptPart 0 4737 headTerm=156302613794 := fiveMomentPart% 4737, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row97-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27136 rowFee≤530250103271 := by
  have middleCost : middleBudget words 1536 27136 160≤20824386709 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27136 1552≤108933548639 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27136) (d:=160) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27136) (d:=1552) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27136) (a:=4737) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4737+j=7777+j+160 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4737+1536+j=7921+j+1552 by omega])
  have bound : (centeredDebit 27136 rowFee:ℝ)≤530250103271 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6273=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7665 stageAt ceilingAt 0 6273=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7665, stageAt, ceilingAt, 6273

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7665
    stageAt ceilingAt 0 6273=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7665
    stageAt ceilingAt 0 6273).symm.trans cached

private theorem checked : checkRowThrough 27536 27552 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=97) (j:=10) (start:=7937) (headCount:=6273) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27536 27552 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27536 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=97) (marks:=530250103271) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row97

namespace Row98

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row98-head.bin" 6289
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2420208, 6289
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27152

private def rowFee : ℕ → ℕ := fees 27152 7953 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27552 27568 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208393918082 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208393918082 from fiveReceiptSum% 208393918082)

private theorem medium : middleWord rowFee=35806513287 := fiveReceiptSum% 35806513287

private theorem headCost : receiptPart 0 4753 headTerm=156539734933 := fiveMomentPart% 4753, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row98-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27152 rowFee≤530265426031 := by
  have middleCost : middleBudget words 1536 27152 176≤20773726125 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27152 1568≤108751533604 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27152) (d:=176) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27152) (d:=1568) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27152) (a:=4753) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4753+j=7777+j+176 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4753+1536+j=7921+j+1568 by omega])
  have bound : (centeredDebit 27152 rowFee:ℝ)≤530265426031 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6289=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7649 stageAt ceilingAt 0 6289=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7649, stageAt, ceilingAt, 6289

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7649
    stageAt ceilingAt 0 6289=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7649
    stageAt ceilingAt 0 6289).symm.trans cached

private theorem checked : checkRowThrough 27552 27568 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=98) (j:=11) (start:=7953) (headCount:=6289) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27552 27568 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27552 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=98) (marks:=530265426031) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row98

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
