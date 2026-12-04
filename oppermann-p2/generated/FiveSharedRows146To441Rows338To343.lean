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

namespace Row338

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row338-head.bin" 6513
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8779617, 768
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 768=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6513=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=768) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28676

private def rowFee : ℕ → ℕ := fees 28676 8177 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29088 29092 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209210368872 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209210368872 from fiveReceiptSum% 209210368872)

private theorem medium : middleWord rowFee=35970480112 := fiveReceiptSum% 35970480112

private theorem headCost : receiptPart 0 4977 headTerm=159728164212 := fiveMomentPart% 4977, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row338-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28676 rowFee≤531515039070 := by
  have middleCost : middleBudget words 512 28676 768≤6852532765 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28676 768≤119753493109 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28676) (d:=768) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28676) (d:=768) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28676) (a:=4977) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4977+j=7409+j+768 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4977+512+j=7921+j+768 by omega])
  have bound : (centeredDebit 28676 rowFee:ℝ)≤531515039070 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6113 stageAt ceilingAt) 0 6513=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6113 stageAt ceilingAt), 6513

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6113
    stageAt ceilingAt 0 6513=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6113
    0 6513 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29088 29092 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=338) (j:=192) (start:=8177) (headCount:=6513) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29088 29092 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29088 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=338) (marks:=531515039070) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row338

namespace Row339

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row339-head.bin" 6517
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8806629, 772
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 772=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6517=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=772) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28680

private def rowFee : ℕ → ℕ := fees 28680 8181 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29092 29096 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209212397624 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209212397624 from fiveReceiptSum% 209212397624)

private theorem medium : middleWord rowFee=35970887546 := fiveReceiptSum% 35970887546

private theorem headCost : receiptPart 0 4981 headTerm=159783477531 := fiveMomentPart% 4981, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row339-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28680 rowFee≤531518470132 := by
  have middleCost : middleBudget words 512 28680 772≤6848326327 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28680 772≤119703381104 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28680) (d:=772) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28680) (d:=772) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28680) (a:=4981) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4981+j=7409+j+772 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4981+512+j=7921+j+772 by omega])
  have bound : (centeredDebit 28680 rowFee:ℝ)≤531518470132 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6109 stageAt ceilingAt) 0 6517=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6109 stageAt ceilingAt), 6517

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6109
    stageAt ceilingAt 0 6517=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6109
    0 6517 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29092 29096 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=339) (j:=193) (start:=8181) (headCount:=6517) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29092 29096 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29092 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=339) (marks:=531518470132) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row339

namespace Row340

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row340-head.bin" 6521
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8833645, 776
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 776=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6521=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=776) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28684

private def rowFee : ℕ → ℕ := fees 28684 8185 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29096 29100 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209214425798 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209214425798 from fiveReceiptSum% 209214425798)

private theorem medium : middleWord rowFee=35971294861 := fiveReceiptSum% 35971294861

private theorem headCost : receiptPart 0 4985 headTerm=159838744746 := fiveMomentPart% 4985, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row340-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28684 rowFee≤531521893192 := by
  have middleCost : middleBudget words 512 28684 776≤6844124146 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28684 776≤119653303641 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28684) (d:=776) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28684) (d:=776) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28684) (a:=4985) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4985+j=7409+j+776 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4985+512+j=7921+j+776 by omega])
  have bound : (centeredDebit 28684 rowFee:ℝ)≤531521893192 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6105 stageAt ceilingAt) 0 6521=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6105 stageAt ceilingAt), 6521

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6105
    stageAt ceilingAt 0 6521=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6105
    0 6521 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29096 29100 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=340) (j:=194) (start:=8185) (headCount:=6521) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29096 29100 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29096 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=340) (marks:=531521893192) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row340

namespace Row341

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row341-head.bin" 6525
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8860665, 780
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 780=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6525=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=780) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28688

private def rowFee : ℕ → ℕ := fees 28688 8189 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29100 29104 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209216453400 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209216453400 from fiveReceiptSum% 209216453400)

private theorem medium : middleWord rowFee=35971702070 := fiveReceiptSum% 35971702070

private theorem headCost : receiptPart 0 4989 headTerm=159893975475 := fiveMomentPart% 4989, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row341-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28688 rowFee≤531525317845 := by
  have middleCost : middleBudget words 512 28688 780≤6839926216 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28688 780≤119603260684 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28688) (d:=780) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28688) (d:=780) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28688) (a:=4989) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4989+j=7409+j+780 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4989+512+j=7921+j+780 by omega])
  have bound : (centeredDebit 28688 rowFee:ℝ)≤531525317845 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6101 stageAt ceilingAt) 0 6525=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6101 stageAt ceilingAt), 6525

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6101
    stageAt ceilingAt 0 6525=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6101
    0 6525 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29100 29104 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=341) (j:=195) (start:=8189) (headCount:=6525) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29100 29104 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29100 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=341) (marks:=531525317845) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row341

namespace Row342

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row342-head.bin" 6529
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8887689, 784
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 784=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6529=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=784) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28692

private def rowFee : ℕ → ℕ := fees 28692 8193 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29104 29108 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209218480455 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209218480455 from fiveReceiptSum% 209218480455)

private theorem medium : middleWord rowFee=35972109160 := fiveReceiptSum% 35972109160

private theorem headCost : receiptPart 0 4993 headTerm=159949169657 := fiveMomentPart% 4993, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row342-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28692 rowFee≤531528744003 := by
  have middleCost : middleBudget words 512 28692 784≤6835732531 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28692 784≤119553252200 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28692) (d:=784) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28692) (d:=784) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28692) (a:=4993) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4993+j=7409+j+784 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4993+512+j=7921+j+784 by omega])
  have bound : (centeredDebit 28692 rowFee:ℝ)≤531528744003 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6097 stageAt ceilingAt) 0 6529=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6097 stageAt ceilingAt), 6529

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6097
    stageAt ceilingAt 0 6529=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6097
    0 6529 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29104 29108 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=342) (j:=196) (start:=8193) (headCount:=6529) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29104 29108 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29104 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=342) (marks:=531528744003) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row342

namespace Row343

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row343-head.bin" 6533
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8914717, 788
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 788=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6533=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=788) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28696

private def rowFee : ℕ → ℕ := fees 28696 8197 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29108 29112 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209220506944 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209220506944 from fiveReceiptSum% 209220506944)

private theorem medium : middleWord rowFee=35972516140 := fiveReceiptSum% 35972516140

private theorem headCost : receiptPart 0 4997 headTerm=160004326565 := fiveMomentPart% 4997, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row343-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28696 rowFee≤531532170885 := by
  have middleCost : middleBudget words 512 28696 788≤6831543083 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28696 788≤119503278153 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28696) (d:=788) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28696) (d:=788) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28696) (a:=4997) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4997+j=7409+j+788 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4997+512+j=7921+j+788 by omega])
  have bound : (centeredDebit 28696 rowFee:ℝ)≤531532170885 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6093 stageAt ceilingAt) 0 6533=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6093 stageAt ceilingAt), 6533

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6093
    stageAt ceilingAt 0 6533=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6093
    0 6533 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29108 29112 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=343) (j:=197) (start:=8197) (headCount:=6533) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29108 29112 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29108 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=343) (marks:=531532170885) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row343

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
