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

namespace Row410

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row410-head.bin" 6801
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10734705, 1056
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1056=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6801=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1056) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28964

private def rowFee : ℕ → ℕ := fees 28964 8465 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29376 29380 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209355006339 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209355006339 from fiveReceiptSum% 209355006339)

private theorem medium : middleWord rowFee=35999527590 := fiveReceiptSum% 35999527590

private theorem headCost : receiptPart 0 5265 headTerm=163612841937 := fiveMomentPart% 5265, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row410-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28964 rowFee≤531759246791 := by
  have middleCost : middleBudget words 512 28964 1056≤6560193755 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28964 1056≤116231677170 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28964) (d:=1056) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28964) (d:=1056) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28964) (a:=5265) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5265+j=7409+j+1056 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5265+512+j=7921+j+1056 by omega])
  have bound : (centeredDebit 28964 rowFee:ℝ)≤531759246791 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5825 stageAt ceilingAt) 0 6801=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5825 stageAt ceilingAt), 6801

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5825
    stageAt ceilingAt 0 6801=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5825
    0 6801 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29376 29380 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=410) (j:=264) (start:=8465) (headCount:=6801) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29376 29380 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29376 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=410) (marks:=531759246791) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row410

namespace Row411

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row411-head.bin" 6805
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10762005, 1060
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1060=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6805=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1060) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28968

private def rowFee : ℕ → ℕ := fees 28968 8469 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29380 29384 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209356994944 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209356994944 from fiveReceiptSum% 209356994944)

private theorem medium : middleWord rowFee=35999926959 := fiveReceiptSum% 35999926959

private theorem headCost : receiptPart 0 5269 headTerm=163665439017 := fiveMomentPart% 5269, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row411-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28968 rowFee≤531762605090 := by
  have middleCost : middleBudget words 512 28968 1060≤6556278724 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28968 1060≤116183965446 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28968) (d:=1060) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28968) (d:=1060) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28968) (a:=5269) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5269+j=7409+j+1060 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5269+512+j=7921+j+1060 by omega])
  have bound : (centeredDebit 28968 rowFee:ℝ)≤531762605090 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5821 stageAt ceilingAt) 0 6805=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5821 stageAt ceilingAt), 6805

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5821
    stageAt ceilingAt 0 6805=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5821
    0 6805 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29380 29384 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=411) (j:=265) (start:=8469) (headCount:=6805) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29380 29384 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29380 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=411) (marks:=531762605090) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row411

namespace Row412

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row412-head.bin" 6809
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10789309, 1064
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1064=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6809=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1064) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28972

private def rowFee : ℕ → ℕ := fees 28972 8473 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29384 29388 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209358983015 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209358983015 from fiveReceiptSum% 209358983015)

private theorem medium : middleWord rowFee=36000326218 := fiveReceiptSum% 36000326218

private theorem headCost : receiptPart 0 5273 headTerm=163717993106 := fiveMomentPart% 5273, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row412-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28972 rowFee≤531765955736 := by
  have middleCost : middleBudget words 512 28972 1064≤6552367535 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28972 1064≤116136285862 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28972) (d:=1064) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28972) (d:=1064) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28972) (a:=5273) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5273+j=7409+j+1064 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5273+512+j=7921+j+1064 by omega])
  have bound : (centeredDebit 28972 rowFee:ℝ)≤531765955736 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5817 stageAt ceilingAt) 0 6809=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5817 stageAt ceilingAt), 6809

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5817
    stageAt ceilingAt 0 6809=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5817
    0 6809 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29384 29388 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=412) (j:=266) (start:=8473) (headCount:=6809) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29384 29388 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29384 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=412) (marks:=531765955736) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row412

namespace Row413

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row413-head.bin" 6813
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10816617, 1068
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1068=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6813=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1068) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28976

private def rowFee : ℕ → ℕ := fees 28976 8477 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29388 29392 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209360970524 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209360970524 from fiveReceiptSum% 209360970524)

private theorem medium : middleWord rowFee=36000725367 := fiveReceiptSum% 36000725367

private theorem headCost : receiptPart 0 5277 headTerm=163770513321 := fiveMomentPart% 5277, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row413-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28976 rowFee≤531769307778 := by
  have middleCost : middleBudget words 512 28976 1068≤6548460182 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28976 1068≤116088638384 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28976) (d:=1068) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28976) (d:=1068) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28976) (a:=5277) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5277+j=7409+j+1068 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5277+512+j=7921+j+1068 by omega])
  have bound : (centeredDebit 28976 rowFee:ℝ)≤531769307778 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5813 stageAt ceilingAt) 0 6813=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5813 stageAt ceilingAt), 6813

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5813
    stageAt ceilingAt 0 6813=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5813
    0 6813 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29388 29392 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=413) (j:=267) (start:=8477) (headCount:=6813) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29388 29392 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29388 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=413) (marks:=531769307778) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row413

namespace Row414

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row414-head.bin" 6817
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10843929, 1072
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1072=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6817=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1072) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28980

private def rowFee : ℕ → ℕ := fees 28980 8481 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29392 29396 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209362957451 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209362957451 from fiveReceiptSum% 209362957451)

private theorem medium : middleWord rowFee=36001124412 := fiveReceiptSum% 36001124412

private theorem headCost : receiptPart 0 5281 headTerm=163822999796 := fiveMomentPart% 5281, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row414-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28980 rowFee≤531772661299 := by
  have middleCost : middleBudget words 512 28980 1072≤6544556659 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28980 1072≤116041022981 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28980) (d:=1072) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28980) (d:=1072) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28980) (a:=5281) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5281+j=7409+j+1072 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5281+512+j=7921+j+1072 by omega])
  have bound : (centeredDebit 28980 rowFee:ℝ)≤531772661299 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5809 stageAt ceilingAt) 0 6817=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5809 stageAt ceilingAt), 6817

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5809
    stageAt ceilingAt 0 6817=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5809
    0 6817 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29392 29396 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=414) (j:=268) (start:=8481) (headCount:=6817) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29392 29396 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29392 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=414) (marks:=531772661299) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row414

namespace Row415

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row415-head.bin" 6821
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10871245, 1076
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1076=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6821=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1076) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28984

private def rowFee : ℕ → ℕ := fees 28984 8485 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29396 29400 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209364943871 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209364943871 from fiveReceiptSum% 209364943871)

private theorem medium : middleWord rowFee=36001523334 := fiveReceiptSum% 36001523334

private theorem headCost : receiptPart 0 5285 headTerm=163875451822 := fiveMomentPart% 5285, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row415-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28984 rowFee≤531776015611 := by
  have middleCost : middleBudget words 512 28984 1076≤6540656961 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28984 1076≤115993439623 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28984) (d:=1076) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28984) (d:=1076) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28984) (a:=5285) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5285+j=7409+j+1076 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5285+512+j=7921+j+1076 by omega])
  have bound : (centeredDebit 28984 rowFee:ℝ)≤531776015611 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5805 stageAt ceilingAt) 0 6821=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5805 stageAt ceilingAt), 6821

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5805
    stageAt ceilingAt 0 6821=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5805
    0 6821 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29396 29400 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=415) (j:=269) (start:=8485) (headCount:=6821) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29396 29400 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29396 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=415) (marks:=531776015611) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row415

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
