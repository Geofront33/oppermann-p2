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

namespace Row386

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row386-head.bin" 6705
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10080705, 960
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 960=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6705=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=960) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28868

private def rowFee : ℕ → ℕ := fees 28868 8369 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29280 29284 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209307114504 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209307114504 from fiveReceiptSum% 209307114504)

private theorem medium : middleWord rowFee=35989909497 := fiveReceiptSum% 35989909497

private theorem headCost : receiptPart 0 5169 headTerm=162339596079 := fiveMomentPart% 5169, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row386-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28868 rowFee≤531678424630 := by
  have middleCost : middleBudget words 512 28868 960≤6655321087 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28868 960≤117386483463 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28868) (d:=960) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28868) (d:=960) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28868) (a:=5169) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5169+j=7409+j+960 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5169+512+j=7921+j+960 by omega])
  have bound : (centeredDebit 28868 rowFee:ℝ)≤531678424630 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5921 stageAt ceilingAt) 0 6705=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5921 stageAt ceilingAt), 6705

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5921
    stageAt ceilingAt 0 6705=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5921
    0 6705 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29280 29284 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=386) (j:=240) (start:=8369) (headCount:=6705) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29280 29284 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29280 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=386) (marks:=531678424630) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row386

namespace Row387

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row387-head.bin" 6709
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10107909, 964
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 964=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6709=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=964) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28872

private def rowFee : ℕ → ℕ := fees 28872 8373 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29284 29288 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209309116335 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209309116335 from fiveReceiptSum% 209309116335)

private theorem medium : middleWord rowFee=35990311527 := fiveReceiptSum% 35990311527

private theorem headCost : receiptPart 0 5173 headTerm=162393076062 := fiveMomentPart% 5173, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row387-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28872 rowFee≤531681806920 := by
  have middleCost : middleBudget words 512 28872 964≤6651312222 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28872 964≤117337990774 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28872) (d:=964) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28872) (d:=964) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28872) (a:=5173) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5173+j=7409+j+964 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5173+512+j=7921+j+964 by omega])
  have bound : (centeredDebit 28872 rowFee:ℝ)≤531681806920 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5917 stageAt ceilingAt) 0 6709=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5917 stageAt ceilingAt), 6709

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5917
    stageAt ceilingAt 0 6709=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5917
    0 6709 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29284 29288 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=387) (j:=241) (start:=8373) (headCount:=6709) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29284 29288 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29284 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=387) (marks:=531681806920) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row387

namespace Row388

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row388-head.bin" 6713
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10135117, 968
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 968=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6713=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=968) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28876

private def rowFee : ℕ → ℕ := fees 28876 8377 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29288 29292 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209311117683 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209311117683 from fiveReceiptSum% 209311117683)

private theorem medium : middleWord rowFee=35990713447 := fiveReceiptSum% 35990713447

private theorem headCost : receiptPart 0 5177 headTerm=162446512034 := fiveMomentPart% 5177, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row388-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28876 rowFee≤531685181491 := by
  have middleCost : middleBudget words 512 28876 968≤6647307329 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28876 968≤117289530998 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28876) (d:=968) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28876) (d:=968) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28876) (a:=5177) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5177+j=7409+j+968 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5177+512+j=7921+j+968 by omega])
  have bound : (centeredDebit 28876 rowFee:ℝ)≤531685181491 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5913 stageAt ceilingAt) 0 6713=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5913 stageAt ceilingAt), 6713

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5913
    stageAt ceilingAt 0 6713=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5913
    0 6713 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29288 29292 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=388) (j:=242) (start:=8377) (headCount:=6713) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29288 29292 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29288 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=388) (marks:=531685181491) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row388

namespace Row389

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row389-head.bin" 6717
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10162329, 972
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 972=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6717=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=972) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28880

private def rowFee : ℕ → ℕ := fees 28880 8381 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29292 29296 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209313118377 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209313118377 from fiveReceiptSum% 209313118377)

private theorem medium : middleWord rowFee=35991115258 := fiveReceiptSum% 35991115258

private theorem headCost : receiptPart 0 5181 headTerm=162499913293 := fiveMomentPart% 5181, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row389-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28880 rowFee≤531688557435 := by
  have middleCost : middleBudget words 512 28880 972≤6643306405 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28880 972≤117241104102 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28880) (d:=972) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28880) (d:=972) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28880) (a:=5181) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5181+j=7409+j+972 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5181+512+j=7921+j+972 by omega])
  have bound : (centeredDebit 28880 rowFee:ℝ)≤531688557435 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5909 stageAt ceilingAt) 0 6717=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5909 stageAt ceilingAt), 6717

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5909
    stageAt ceilingAt 0 6717=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5909
    0 6717 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29292 29296 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=389) (j:=243) (start:=8381) (headCount:=6717) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29292 29296 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29292 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=389) (marks:=531688557435) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row389

namespace Row390

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row390-head.bin" 6721
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10189545, 976
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 976=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6721=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=976) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28884

private def rowFee : ℕ → ℕ := fees 28884 8385 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29296 29300 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209315118580 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209315118580 from fiveReceiptSum% 209315118580)

private theorem medium : middleWord rowFee=35991516951 := fiveReceiptSum% 35991516951

private theorem headCost : receiptPart 0 5185 headTerm=162553279974 := fiveMomentPart% 5185, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row390-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28884 rowFee≤531691935004 := by
  have middleCost : middleBudget words 512 28884 976≤6639309444 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28884 976≤117192710055 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28884) (d:=976) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28884) (d:=976) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28884) (a:=5185) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5185+j=7409+j+976 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5185+512+j=7921+j+976 by omega])
  have bound : (centeredDebit 28884 rowFee:ℝ)≤531691935004 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5905 stageAt ceilingAt) 0 6721=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5905 stageAt ceilingAt), 6721

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5905
    stageAt ceilingAt 0 6721=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5905
    0 6721 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29296 29300 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=390) (j:=244) (start:=8385) (headCount:=6721) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29296 29300 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29296 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=390) (marks:=531691935004) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row390

namespace Row391

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row391-head.bin" 6725
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10216765, 980
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 980=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6725=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=980) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28888

private def rowFee : ℕ → ℕ := fees 28888 8389 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29300 29304 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209317118193 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209317118193 from fiveReceiptSum% 209317118193)

private theorem medium : middleWord rowFee=35991918537 := fiveReceiptSum% 35991918537

private theorem headCost : receiptPart 0 5189 headTerm=162606611287 := fiveMomentPart% 5189, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row391-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28888 rowFee≤531695313279 := by
  have middleCost : middleBudget words 512 28888 980≤6635316439 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28888 980≤117144348823 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28888) (d:=980) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28888) (d:=980) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28888) (a:=5189) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5189+j=7409+j+980 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5189+512+j=7921+j+980 by omega])
  have bound : (centeredDebit 28888 rowFee:ℝ)≤531695313279 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5901 stageAt ceilingAt) 0 6725=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5901 stageAt ceilingAt), 6725

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5901
    stageAt ceilingAt 0 6725=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5901
    0 6725 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29300 29304 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=391) (j:=245) (start:=8389) (headCount:=6725) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29300 29304 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29300 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=391) (marks:=531695313279) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row391

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
