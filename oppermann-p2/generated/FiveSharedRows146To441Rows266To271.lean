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

namespace Row266

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row266-head.bin" 6225
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6845265, 480
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 480=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6225=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=480) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28388

private def rowFee : ℕ → ℕ := fees 28388 7889 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28800 28804 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209062796667 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209062796667 from fiveReceiptSum% 209062796667)

private theorem medium : middleWord rowFee=35940843276 := fiveReceiptSum% 35940843276

private theorem headCost : receiptPart 0 4689 headTerm=155640221156 := fiveMomentPart% 4689, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row266-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28388 rowFee≤531265525158 := by
  have middleCost : middleBudget words 512 28388 480≤7166997988 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28388 480≤123454666071 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28388) (d:=480) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28388) (d:=480) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28388) (a:=4689) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4689+j=7409+j+480 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4689+512+j=7921+j+480 by omega])
  have bound : (centeredDebit 28388 rowFee:ℝ)≤531265525158 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6401 stageAt ceilingAt) 0 6225=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6401 stageAt ceilingAt), 6225

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6401
    stageAt ceilingAt 0 6225=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6401
    0 6225 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28800 28804 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=266) (j:=120) (start:=7889) (headCount:=6225) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28800 28804 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28800 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=266) (marks:=531265525158) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row266

namespace Row267

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row267-head.bin" 6229
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6871989, 484
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 484=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6229=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=484) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28392

private def rowFee : ℕ → ℕ := fees 28392 7893 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28804 28808 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209064866778 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209064866778 from fiveReceiptSum% 209064866778)

private theorem medium : middleWord rowFee=35941259021 := fiveReceiptSum% 35941259021

private theorem headCost : receiptPart 0 4693 headTerm=155698465438 := fiveMomentPart% 4693, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row267-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28392 rowFee≤531269030974 := by
  have middleCost : middleBudget words 512 28392 484≤7162468049 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28392 484≤123401971688 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28392) (d:=484) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28392) (d:=484) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28392) (a:=4693) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4693+j=7409+j+484 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4693+512+j=7921+j+484 by omega])
  have bound : (centeredDebit 28392 rowFee:ℝ)≤531269030974 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6397 stageAt ceilingAt) 0 6229=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6397 stageAt ceilingAt), 6229

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6397
    stageAt ceilingAt 0 6229=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6397
    0 6229 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28804 28808 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=267) (j:=121) (start:=7893) (headCount:=6229) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28804 28808 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28804 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=267) (marks:=531269030974) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row267

namespace Row268

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row268-head.bin" 6233
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6898717, 488
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 488=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6233=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=488) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28396

private def rowFee : ℕ → ℕ := fees 28396 7897 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28808 28812 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209066936310 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209066936310 from fiveReceiptSum% 209066936310)

private theorem medium : middleWord rowFee=35941674642 := fiveReceiptSum% 35941674642

private theorem headCost : receiptPart 0 4697 headTerm=155756660405 := fiveMomentPart% 4697, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row268-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28396 rowFee≤531272528705 := by
  have middleCost : middleBudget words 512 28396 488≤7157942844 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28396 488≤123349314504 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28396) (d:=488) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28396) (d:=488) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28396) (a:=4697) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4697+j=7409+j+488 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4697+512+j=7921+j+488 by omega])
  have bound : (centeredDebit 28396 rowFee:ℝ)≤531272528705 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6393 stageAt ceilingAt) 0 6233=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6393 stageAt ceilingAt), 6233

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6393
    stageAt ceilingAt 0 6233=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6393
    0 6233 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28808 28812 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=268) (j:=122) (start:=7897) (headCount:=6233) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28808 28812 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28808 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=268) (marks:=531272528705) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row268

namespace Row269

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row269-head.bin" 6237
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6925449, 492
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 492=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6237=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=492) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28400

private def rowFee : ℕ → ℕ := fees 28400 7901 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28812 28816 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209069005269 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209069005269 from fiveReceiptSum% 209069005269)

private theorem medium : middleWord rowFee=35942090151 := fiveReceiptSum% 35942090151

private theorem headCost : receiptPart 0 4701 headTerm=155814815739 := fiveMomentPart% 4701, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row269-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28400 rowFee≤531276028006 := by
  have middleCost : middleBudget words 512 28400 492≤7153422366 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28400 492≤123296694481 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28400) (d:=492) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28400) (d:=492) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28400) (a:=4701) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4701+j=7409+j+492 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4701+512+j=7921+j+492 by omega])
  have bound : (centeredDebit 28400 rowFee:ℝ)≤531276028006 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6389 stageAt ceilingAt) 0 6237=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6389 stageAt ceilingAt), 6237

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6389
    stageAt ceilingAt 0 6237=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6389
    0 6237 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28812 28816 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=269) (j:=123) (start:=7901) (headCount:=6237) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28812 28816 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28812 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=269) (marks:=531276028006) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row269

namespace Row270

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row270-head.bin" 6241
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6952185, 496
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 496=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6241=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=496) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28404

private def rowFee : ℕ → ℕ := fees 28404 7905 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28816 28820 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209071073637 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209071073637 from fiveReceiptSum% 209071073637)

private theorem medium : middleWord rowFee=35942505536 := fiveReceiptSum% 35942505536

private theorem headCost : receiptPart 0 4705 headTerm=155872931517 := fiveMomentPart% 4705, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row270-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28404 rowFee≤531279528875 := by
  have middleCost : middleBudget words 512 28404 496≤7148906607 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28404 496≤123244111578 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28404) (d:=496) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28404) (d:=496) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28404) (a:=4705) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4705+j=7409+j+496 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4705+512+j=7921+j+496 by omega])
  have bound : (centeredDebit 28404 rowFee:ℝ)≤531279528875 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6385 stageAt ceilingAt) 0 6241=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6385 stageAt ceilingAt), 6241

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6385
    stageAt ceilingAt 0 6241=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6385
    0 6241 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28816 28820 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=270) (j:=124) (start:=7905) (headCount:=6241) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28816 28820 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28816 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=270) (marks:=531279528875) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row270

namespace Row271

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row271-head.bin" 6245
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6978925, 500
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 500=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6245=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=500) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28408

private def rowFee : ℕ → ℕ := fees 28408 7909 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28820 28824 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209073141394 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209073141394 from fiveReceiptSum% 209073141394)

private theorem medium : middleWord rowFee=35942920813 := fiveReceiptSum% 35942920813

private theorem headCost : receiptPart 0 4709 headTerm=155931006858 := fiveMomentPart% 4709, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row271-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28408 rowFee≤531283030384 := by
  have middleCost : middleBudget words 512 28408 500≤7144395560 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28408 500≤123191565759 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28408) (d:=500) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28408) (d:=500) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28408) (a:=4709) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4709+j=7409+j+500 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4709+512+j=7921+j+500 by omega])
  have bound : (centeredDebit 28408 rowFee:ℝ)≤531283030384 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6381 stageAt ceilingAt) 0 6245=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6381 stageAt ceilingAt), 6245

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6381
    stageAt ceilingAt 0 6245=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6381
    0 6245 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28820 28824 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=271) (j:=125) (start:=7909) (headCount:=6245) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28820 28824 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28820 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=271) (marks:=531283030384) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row271

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
