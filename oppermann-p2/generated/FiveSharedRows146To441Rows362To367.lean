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

namespace Row362

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row362-head.bin" 6609
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9429009, 864
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 864=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6609=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=864) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28772

private def rowFee : ℕ → ℕ := fees 28772 8273 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29184 29188 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209258903092 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209258903092 from fiveReceiptSum% 209258903092)

private theorem medium : middleWord rowFee=35980227219 := fiveReceiptSum% 35980227219

private theorem headCost : receiptPart 0 5073 headTerm=161044884609 := fiveMomentPart% 5073, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row362-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28772 rowFee≤531597023871 := by
  have middleCost : middleBudget words 512 28772 864≤6752740798 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28772 864≤118560268153 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28772) (d:=864) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28772) (d:=864) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28772) (a:=5073) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5073+j=7409+j+864 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5073+512+j=7921+j+864 by omega])
  have bound : (centeredDebit 28772 rowFee:ℝ)≤531597023871 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6017 stageAt ceilingAt) 0 6609=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6017 stageAt ceilingAt), 6609

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6017
    stageAt ceilingAt 0 6609=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6017
    0 6609 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29184 29188 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=362) (j:=216) (start:=8273) (headCount:=6609) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29184 29188 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29184 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=362) (marks:=531597023871) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row362

namespace Row363

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row363-head.bin" 6613
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9456117, 868
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 868=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6613=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=868) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28776

private def rowFee : ℕ → ℕ := fees 28776 8277 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29188 29192 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209260918304 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209260918304 from fiveReceiptSum% 209260918304)

private theorem medium : middleWord rowFee=35980631935 := fiveReceiptSum% 35980631935

private theorem headCost : receiptPart 0 5077 headTerm=161099269713 := fiveMomentPart% 5077, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row363-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28776 rowFee≤531600430380 := by
  have middleCost : middleBudget words 512 28776 868≤6748634847 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28776 868≤118510975581 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28776) (d:=868) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28776) (d:=868) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28776) (a:=5077) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5077+j=7409+j+868 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5077+512+j=7921+j+868 by omega])
  have bound : (centeredDebit 28776 rowFee:ℝ)≤531600430380 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6013 stageAt ceilingAt) 0 6613=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6013 stageAt ceilingAt), 6613

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6013
    stageAt ceilingAt 0 6613=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6013
    0 6613 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29188 29192 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=363) (j:=217) (start:=8277) (headCount:=6613) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29188 29192 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29188 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=363) (marks:=531600430380) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row363

namespace Row364

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row364-head.bin" 6617
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9483229, 872
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 872=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6617=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=872) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28780

private def rowFee : ℕ → ℕ := fees 28780 8281 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29192 29196 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209262932994 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209262932994 from fiveReceiptSum% 209262932994)

private theorem medium : middleWord rowFee=35981036540 := fiveReceiptSum% 35981036540

private theorem headCost : receiptPart 0 5081 headTerm=161153609862 := fiveMomentPart% 5081, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row364-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28780 rowFee≤531603829127 := by
  have middleCost : middleBudget words 512 28780 872≤6744533008 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28780 872≤118461716723 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28780) (d:=872) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28780) (d:=872) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28780) (a:=5081) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5081+j=7409+j+872 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5081+512+j=7921+j+872 by omega])
  have bound : (centeredDebit 28780 rowFee:ℝ)≤531603829127 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6009 stageAt ceilingAt) 0 6617=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6009 stageAt ceilingAt), 6617

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6009
    stageAt ceilingAt 0 6617=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6009
    0 6617 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29192 29196 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=364) (j:=218) (start:=8281) (headCount:=6617) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29192 29196 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29192 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=364) (marks:=531603829127) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row364

namespace Row365

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row365-head.bin" 6621
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9510345, 876
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 876=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6621=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=876) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28784

private def rowFee : ℕ → ℕ := fees 28784 8285 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29196 29200 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209264947101 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209264947101 from fiveReceiptSum% 209264947101)

private theorem medium : middleWord rowFee=35981441033 := fiveReceiptSum% 35981441033

private theorem headCost : receiptPart 0 5085 headTerm=161207914378 := fiveMomentPart% 5085, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row365-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28784 rowFee≤531607229333 := by
  have middleCost : middleBudget words 512 28784 876≤6740435275 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28784 876≤118412491546 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28784) (d:=876) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28784) (d:=876) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28784) (a:=5085) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5085+j=7409+j+876 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5085+512+j=7921+j+876 by omega])
  have bound : (centeredDebit 28784 rowFee:ℝ)≤531607229333 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6005 stageAt ceilingAt) 0 6621=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6005 stageAt ceilingAt), 6621

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6005
    stageAt ceilingAt 0 6621=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6005
    0 6621 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29196 29200 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=365) (j:=219) (start:=8285) (headCount:=6621) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29196 29200 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29196 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=365) (marks:=531607229333) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row365

namespace Row366

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row366-head.bin" 6625
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9537465, 880
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 880=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6625=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=880) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28788

private def rowFee : ℕ → ℕ := fees 28788 8289 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29200 29204 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209266960649 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209266960649 from fiveReceiptSum% 209266960649)

private theorem medium : middleWord rowFee=35981845414 := fiveReceiptSum% 35981845414

private theorem headCost : receiptPart 0 5089 headTerm=161262183351 := fiveMomentPart% 5089, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row366-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28788 rowFee≤531610631071 := by
  have middleCost : middleBudget words 512 28788 880≤6736341642 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28788 880≤118363300015 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28788) (d:=880) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28788) (d:=880) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28788) (a:=5089) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5089+j=7409+j+880 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5089+512+j=7921+j+880 by omega])
  have bound : (centeredDebit 28788 rowFee:ℝ)≤531610631071 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6001 stageAt ceilingAt) 0 6625=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6001 stageAt ceilingAt), 6625

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6001
    stageAt ceilingAt 0 6625=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6001
    0 6625 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29200 29204 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=366) (j:=220) (start:=8289) (headCount:=6625) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29200 29204 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29200 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=366) (marks:=531610631071) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row366

namespace Row367

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row367-head.bin" 6629
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9564589, 884
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 884=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6629=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=884) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28792

private def rowFee : ℕ → ℕ := fees 28792 8293 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29204 29208 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209268973647 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209268973647 from fiveReceiptSum% 209268973647)

private theorem medium : middleWord rowFee=35982249679 := fiveReceiptSum% 35982249679

private theorem headCost : receiptPart 0 5093 headTerm=161316416029 := fiveMomentPart% 5093, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row367-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28792 rowFee≤531614033556 := by
  have middleCost : middleBudget words 512 28792 884≤6732252104 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28792 884≤118314142097 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28792) (d:=884) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28792) (d:=884) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28792) (a:=5093) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5093+j=7409+j+884 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5093+512+j=7921+j+884 by omega])
  have bound : (centeredDebit 28792 rowFee:ℝ)≤531614033556 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5997 stageAt ceilingAt) 0 6629=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5997 stageAt ceilingAt), 6629

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5997
    stageAt ceilingAt 0 6629=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5997
    0 6629 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29204 29208 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=367) (j:=221) (start:=8293) (headCount:=6629) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29204 29208 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29204 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=367) (marks:=531614033556) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row367

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
