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

namespace Row200

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row200-head.bin" 5961
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5090325, 216
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 216=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5961=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=216) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28124

private def rowFee : ℕ → ℕ := fees 28124 7625 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28536 28540 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208924867064 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208924867064 from fiveReceiptSum% 208924867064)

private theorem medium : middleWord rowFee=35913142992 := fiveReceiptSum% 35913142992

private theorem headCost : receiptPart 0 4425 headTerm=151700057408 := fiveMomentPart% 4425, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row200-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28124 rowFee≤531031612097 := by
  have middleCost : middleBudget words 512 28124 216≤7476808320 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28124 216≤127016736313 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28124) (d:=216) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28124) (d:=216) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28124) (a:=4425) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4425+j=7409+j+216 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4425+512+j=7921+j+216 by omega])
  have bound : (centeredDebit 28124 rowFee:ℝ)≤531031612097 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6665 stageAt ceilingAt) 0 5961=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6665 stageAt ceilingAt), 5961

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6665
    stageAt ceilingAt 0 5961=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6665
    0 5961 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28536 28540 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=200) (j:=54) (start:=7625) (headCount:=5961) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28536 28540 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28536 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=200) (marks:=531031612097) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row200

namespace Row201

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row201-head.bin" 5965
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5116785, 220
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 220=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5965=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=220) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28128

private def rowFee : ℕ → ℕ := fees 28128 7629 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28540 28544 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208926976214 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208926976214 from fiveReceiptSum% 208926976214)

private theorem medium : middleWord rowFee=35913566572 := fiveReceiptSum% 35913566572

private theorem headCost : receiptPart 0 4429 headTerm=151761271415 := fiveMomentPart% 4429, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row201-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28128 rowFee≤531035261862 := by
  have middleCost : middleBudget words 512 28128 220≤7471949537 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28128 220≤126961498124 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28128) (d:=220) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28128) (d:=220) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28128) (a:=4429) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4429+j=7409+j+220 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4429+512+j=7921+j+220 by omega])
  have bound : (centeredDebit 28128 rowFee:ℝ)≤531035261862 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6661 stageAt ceilingAt) 0 5965=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6661 stageAt ceilingAt), 5965

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6661
    stageAt ceilingAt 0 5965=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6661
    0 5965 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28540 28544 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=201) (j:=55) (start:=7629) (headCount:=5965) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28540 28544 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28540 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=201) (marks:=531035261862) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row201

namespace Row202

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row202-head.bin" 5969
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5143249, 224
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 224=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5969=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=224) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28132

private def rowFee : ℕ → ℕ := fees 28132 7633 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28544 28548 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208929084779 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208929084779 from fiveReceiptSum% 208929084779)

private theorem medium : middleWord rowFee=35913990027 := fiveReceiptSum% 35913990027

private theorem headCost : receiptPart 0 4433 headTerm=151822431693 := fiveMomentPart% 4433, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row202-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28132 rowFee≤531038902311 := by
  have middleCost : middleBudget words 512 28132 224≤7467095989 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28132 224≤126906299823 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28132) (d:=224) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28132) (d:=224) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28132) (a:=4433) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4433+j=7409+j+224 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4433+512+j=7921+j+224 by omega])
  have bound : (centeredDebit 28132 rowFee:ℝ)≤531038902311 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6657 stageAt ceilingAt) 0 5969=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6657 stageAt ceilingAt), 5969

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6657
    stageAt ceilingAt 0 5969=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6657
    0 5969 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28544 28548 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=202) (j:=56) (start:=7633) (headCount:=5969) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28544 28548 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28544 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=202) (marks:=531038902311) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row202

namespace Row203

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row203-head.bin" 5973
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5169717, 228
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 228=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5973=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=228) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28136

private def rowFee : ℕ → ℕ := fees 28136 7637 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28548 28552 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208931192742 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208931192742 from fiveReceiptSum% 208931192742)

private theorem medium : middleWord rowFee=35914413368 := fiveReceiptSum% 35914413368

private theorem headCost : receiptPart 0 4437 headTerm=151883538148 := fiveMomentPart% 4437, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row203-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28136 rowFee≤531042533292 := by
  have middleCost : middleBudget words 512 28136 228≤7462247667 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28136 228≤126851141367 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28136) (d:=228) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28136) (d:=228) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28136) (a:=4437) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4437+j=7409+j+228 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4437+512+j=7921+j+228 by omega])
  have bound : (centeredDebit 28136 rowFee:ℝ)≤531042533292 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6653 stageAt ceilingAt) 0 5973=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6653 stageAt ceilingAt), 5973

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6653
    stageAt ceilingAt 0 5973=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6653
    0 5973 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28548 28552 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=203) (j:=57) (start:=7637) (headCount:=5973) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28548 28552 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28548 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=203) (marks:=531042533292) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row203

namespace Row204

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row204-head.bin" 5977
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5196189, 232
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 232=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5977=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=232) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28140

private def rowFee : ℕ → ℕ := fees 28140 7641 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28552 28556 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208933300116 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208933300116 from fiveReceiptSum% 208933300116)

private theorem medium : middleWord rowFee=35914836592 := fiveReceiptSum% 35914836592

private theorem headCost : receiptPart 0 4441 headTerm=151944591098 := fiveMomentPart% 4441, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row204-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28140 rowFee≤531046155085 := by
  have middleCost : middleBudget words 512 28140 232≤7457404564 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28140 232≤126796022715 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28140) (d:=232) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28140) (d:=232) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28140) (a:=4441) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4441+j=7409+j+232 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4441+512+j=7921+j+232 by omega])
  have bound : (centeredDebit 28140 rowFee:ℝ)≤531046155085 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6649 stageAt ceilingAt) 0 5977=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6649 stageAt ceilingAt), 5977

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6649
    stageAt ceilingAt 0 5977=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6649
    0 5977 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28552 28556 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=204) (j:=58) (start:=7641) (headCount:=5977) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28552 28556 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28552 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=204) (marks:=531046155085) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row204

namespace Row205

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row205-head.bin" 5981
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5222665, 236
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 236=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5981=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=236) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28144

private def rowFee : ℕ → ℕ := fees 28144 7645 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28556 28560 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208935406864 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208935406864 from fiveReceiptSum% 208935406864)

private theorem medium : middleWord rowFee=35915259687 := fiveReceiptSum% 35915259687

private theorem headCost : receiptPart 0 4445 headTerm=152005590494 := fiveMomentPart% 4445, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row205-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28144 rowFee≤531049767540 := by
  have middleCost : middleBudget words 512 28144 236≤7452566672 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28144 236≤126740943823 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28144) (d:=236) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28144) (d:=236) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28144) (a:=4445) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4445+j=7409+j+236 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4445+512+j=7921+j+236 by omega])
  have bound : (centeredDebit 28144 rowFee:ℝ)≤531049767540 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6645 stageAt ceilingAt) 0 5981=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6645 stageAt ceilingAt), 5981

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6645
    stageAt ceilingAt 0 5981=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6645
    0 5981 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28556 28560 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=205) (j:=59) (start:=7645) (headCount:=5981) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28556 28560 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28556 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=205) (marks:=531049767540) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row205

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
