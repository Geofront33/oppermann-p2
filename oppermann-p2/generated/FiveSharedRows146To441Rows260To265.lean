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

namespace Row260

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row260-head.bin" 6201
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6685005, 456
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 456=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6201=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=456) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28364

private def rowFee : ℕ → ℕ := fees 28364 7865 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28776 28780 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209050363715 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209050363715 from fiveReceiptSum% 209050363715)

private theorem medium : middleWord rowFee=35938346382 := fiveReceiptSum% 35938346382

private theorem headCost : receiptPart 0 4665 headTerm=155289884454 := fiveMomentPart% 4665, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row260-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28364 rowFee≤531244487709 := by
  have middleCost : middleBudget words 512 28364 456≤7194277430 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28364 456≤123771615728 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28364) (d:=456) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28364) (d:=456) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28364) (a:=4665) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4665+j=7409+j+456 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4665+512+j=7921+j+456 by omega])
  have bound : (centeredDebit 28364 rowFee:ℝ)≤531244487709 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6425 stageAt ceilingAt) 0 6201=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6425 stageAt ceilingAt), 6201

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6425
    stageAt ceilingAt 0 6201=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6425
    0 6201 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28776 28780 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=260) (j:=114) (start:=7865) (headCount:=6201) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28776 28780 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28776 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=260) (marks:=531244487709) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row260

namespace Row261

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row261-head.bin" 6205
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6711705, 460
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 460=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6205=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=460) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28368

private def rowFee : ℕ → ℕ := fees 28368 7869 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28780 28784 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209052437327 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209052437327 from fiveReceiptSum% 209052437327)

private theorem medium : middleWord rowFee=35938762823 := fiveReceiptSum% 35938762823

private theorem headCost : receiptPart 0 4669 headTerm=155348378951 := fiveMomentPart% 4669, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row261-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28368 rowFee≤531247995373 := by
  have middleCost : middleBudget words 512 28368 460≤7189718939 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28368 460≤123718697333 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28368) (d:=460) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28368) (d:=460) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28368) (a:=4669) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4669+j=7409+j+460 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4669+512+j=7921+j+460 by omega])
  have bound : (centeredDebit 28368 rowFee:ℝ)≤531247995373 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6421 stageAt ceilingAt) 0 6205=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6421 stageAt ceilingAt), 6205

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6421
    stageAt ceilingAt 0 6205=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6421
    0 6205 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28780 28784 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=261) (j:=115) (start:=7869) (headCount:=6205) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28780 28784 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28780 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=261) (marks:=531247995373) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row261

namespace Row262

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row262-head.bin" 6209
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6738409, 464
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 464=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6209=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=464) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28372

private def rowFee : ℕ → ℕ := fees 28372 7873 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28784 28788 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209054510357 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209054510357 from fiveReceiptSum% 209054510357)

private theorem medium : middleWord rowFee=35939179150 := fiveReceiptSum% 35939179150

private theorem headCost : receiptPart 0 4673 headTerm=155406833547 := fiveMomentPart% 4673, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row262-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28372 rowFee≤531251504649 := by
  have middleCost : middleBudget words 512 28372 464≤7185165224 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28372 464≤123665816371 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28372) (d:=464) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28372) (d:=464) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28372) (a:=4673) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4673+j=7409+j+464 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4673+512+j=7921+j+464 by omega])
  have bound : (centeredDebit 28372 rowFee:ℝ)≤531251504649 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6417 stageAt ceilingAt) 0 6209=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6417 stageAt ceilingAt), 6209

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6417
    stageAt ceilingAt 0 6209=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6417
    0 6209 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28784 28788 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=262) (j:=116) (start:=7873) (headCount:=6209) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28784 28788 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28784 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=262) (marks:=531251504649) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row262

namespace Row263

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row263-head.bin" 6213
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6765117, 468
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 468=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6213=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=468) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28376

private def rowFee : ℕ → ℕ := fees 28376 7877 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28788 28792 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209056582794 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209056582794 from fiveReceiptSum% 209056582794)

private theorem medium : middleWord rowFee=35939595362 := fiveReceiptSum% 35939595362

private theorem headCost : receiptPart 0 4677 headTerm=155465247343 := fiveMomentPart% 4677, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row263-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28376 rowFee≤531255014581 := by
  have middleCost : middleBudget words 512 28376 468≤7180616279 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28376 468≤123612972803 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28376) (d:=468) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28376) (d:=468) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28376) (a:=4677) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4677+j=7409+j+468 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4677+512+j=7921+j+468 by omega])
  have bound : (centeredDebit 28376 rowFee:ℝ)≤531255014581 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6413 stageAt ceilingAt) 0 6213=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6413 stageAt ceilingAt), 6213

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6413
    stageAt ceilingAt 0 6213=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6413
    0 6213 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28788 28792 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=263) (j:=117) (start:=7877) (headCount:=6213) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28788 28792 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28788 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=263) (marks:=531255014581) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row263

namespace Row264

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row264-head.bin" 6217
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6791829, 472
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 472=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6217=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=472) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28380

private def rowFee : ℕ → ℕ := fees 28380 7881 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28792 28796 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209058654678 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209058654678 from fiveReceiptSum% 209058654678)

private theorem medium : middleWord rowFee=35940011453 := fiveReceiptSum% 35940011453

private theorem headCost : receiptPart 0 4681 headTerm=155523611827 := fiveMomentPart% 4681, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row264-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28380 rowFee≤531258516643 := by
  have middleCost : middleBudget words 512 28380 472≤7176072096 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28380 472≤123560166589 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28380) (d:=472) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28380) (d:=472) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28380) (a:=4681) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4681+j=7409+j+472 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4681+512+j=7921+j+472 by omega])
  have bound : (centeredDebit 28380 rowFee:ℝ)≤531258516643 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6409 stageAt ceilingAt) 0 6217=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6409 stageAt ceilingAt), 6217

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6409
    stageAt ceilingAt 0 6217=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6409
    0 6217 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28792 28796 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=264) (j:=118) (start:=7881) (headCount:=6217) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28792 28796 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28792 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=264) (marks:=531258516643) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row264

namespace Row265

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row265-head.bin" 6221
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6818545, 476
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 476=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6221=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=476) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28384

private def rowFee : ℕ → ℕ := fees 28384 7885 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28796 28800 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209060725948 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209060725948 from fiveReceiptSum% 209060725948)

private theorem medium : middleWord rowFee=35940427422 := fiveReceiptSum% 35940427422

private theorem headCost : receiptPart 0 4685 headTerm=155581936373 := fiveMomentPart% 4685, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row265-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28384 rowFee≤531262020103 := by
  have middleCost : middleBudget words 512 28384 476≤7171532668 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28384 476≤123507397692 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28384) (d:=476) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28384) (d:=476) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28384) (a:=4685) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4685+j=7409+j+476 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4685+512+j=7921+j+476 by omega])
  have bound : (centeredDebit 28384 rowFee:ℝ)≤531262020103 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6405 stageAt ceilingAt) 0 6221=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6405 stageAt ceilingAt), 6221

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6405
    stageAt ceilingAt 0 6221=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6405
    0 6221 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28796 28800 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=265) (j:=119) (start:=7885) (headCount:=6221) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28796 28800 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28796 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=265) (marks:=531262020103) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row265

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
