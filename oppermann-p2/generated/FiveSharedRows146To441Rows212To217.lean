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

namespace Row212

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row212-head.bin" 6009
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5408109, 264
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 264=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6009=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=264) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28172

private def rowFee : ℕ → ℕ := fees 28172 7673 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28584 28588 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208950137446 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208950137446 from fiveReceiptSum% 208950137446)

private theorem medium : middleWord rowFee=35918218017 := fiveReceiptSum% 35918218017

private theorem headCost : receiptPart 0 4473 headTerm=152431111859 := fiveMomentPart% 4473, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row212-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28172 rowFee≤531074815272 := by
  have middleCost : middleBudget words 512 28172 264≤7418846641 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28172 264≤126356501309 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28172) (d:=264) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28172) (d:=264) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28172) (a:=4473) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4473+j=7409+j+264 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4473+512+j=7921+j+264 by omega])
  have bound : (centeredDebit 28172 rowFee:ℝ)≤531074815272 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6617 stageAt ceilingAt) 0 6009=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6617 stageAt ceilingAt), 6009

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6617
    stageAt ceilingAt 0 6009=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6617
    0 6009 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28584 28588 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=212) (j:=66) (start:=7673) (headCount:=6009) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28584 28588 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28584 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=212) (marks:=531074815272) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row212

namespace Row213

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row213-head.bin" 6013
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5434617, 268
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 268=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6013=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=268) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28176

private def rowFee : ℕ → ℕ := fees 28176 7677 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28588 28592 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208952239429 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208952239429 from fiveReceiptSum% 208952239429)

private theorem medium : middleWord rowFee=35918640157 := fiveReceiptSum% 35918640157

private theorem headCost : receiptPart 0 4477 headTerm=152491705400 := fiveMomentPart% 4477, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row213-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28176 rowFee≤531078374105 := by
  have middleCost : middleBudget words 512 28176 268≤7414050144 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28176 268≤126301738975 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28176) (d:=268) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28176) (d:=268) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28176) (a:=4477) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4477+j=7409+j+268 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4477+512+j=7921+j+268 by omega])
  have bound : (centeredDebit 28176 rowFee:ℝ)≤531078374105 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6613 stageAt ceilingAt) 0 6013=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6613 stageAt ceilingAt), 6013

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6613
    stageAt ceilingAt 0 6013=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6613
    0 6013 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28588 28592 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=213) (j:=67) (start:=7677) (headCount:=6013) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28588 28592 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28588 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=213) (marks:=531078374105) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row213

namespace Row214

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row214-head.bin" 6017
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5461129, 272
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 272=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6017=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=272) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28180

private def rowFee : ℕ → ℕ := fees 28180 7681 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28592 28596 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208954340798 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208954340798 from fiveReceiptSum% 208954340798)

private theorem medium : middleWord rowFee=35919062176 := fiveReceiptSum% 35919062176

private theorem headCost : receiptPart 0 4481 headTerm=152552256709 := fiveMomentPart% 4481, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row214-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28180 rowFee≤531081934489 := by
  have middleCost : middleBudget words 512 28180 272≤7409258785 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28180 272≤126247016021 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28180) (d:=272) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28180) (d:=272) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28180) (a:=4481) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4481+j=7409+j+272 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4481+512+j=7921+j+272 by omega])
  have bound : (centeredDebit 28180 rowFee:ℝ)≤531081934489 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6609 stageAt ceilingAt) 0 6017=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6609 stageAt ceilingAt), 6017

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6609
    stageAt ceilingAt 0 6017=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6609
    0 6017 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28592 28596 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=214) (j:=68) (start:=7681) (headCount:=6017) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28592 28596 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28592 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=214) (marks:=531081934489) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row214

namespace Row215

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row215-head.bin" 6021
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5487645, 276
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 276=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6021=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=276) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28184

private def rowFee : ℕ → ℕ := fees 28184 7685 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28596 28600 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208956441596 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208956441596 from fiveReceiptSum% 208956441596)

private theorem medium : middleWord rowFee=35919484077 := fiveReceiptSum% 35919484077

private theorem headCost : receiptPart 0 4485 headTerm=152612765029 := fiveMomentPart% 4485, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row215-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28184 rowFee≤531085495664 := by
  have middleCost : middleBudget words 512 28184 276≤7404472557 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28184 276≤126192332405 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28184) (d:=276) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28184) (d:=276) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28184) (a:=4485) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4485+j=7409+j+276 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4485+512+j=7921+j+276 by omega])
  have bound : (centeredDebit 28184 rowFee:ℝ)≤531085495664 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6605 stageAt ceilingAt) 0 6021=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6605 stageAt ceilingAt), 6021

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6605
    stageAt ceilingAt 0 6021=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6605
    0 6021 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28596 28600 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=215) (j:=69) (start:=7685) (headCount:=6021) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28596 28600 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28596 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=215) (marks:=531085495664) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row215

namespace Row216

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row216-head.bin" 6025
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5514165, 280
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 280=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6025=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=280) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28188

private def rowFee : ℕ → ℕ := fees 28188 7689 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28600 28604 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208958541763 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208958541763 from fiveReceiptSum% 208958541763)

private theorem medium : middleWord rowFee=35919905853 := fiveReceiptSum% 35919905853

private theorem headCost : receiptPart 0 4489 headTerm=152673221474 := fiveMomentPart% 4489, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row216-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28188 rowFee≤531089048626 := by
  have middleCost : middleBudget words 512 28188 280≤7399691451 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28188 280≤126137688085 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28188) (d:=280) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28188) (d:=280) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28188) (a:=4489) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4489+j=7409+j+280 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4489+512+j=7921+j+280 by omega])
  have bound : (centeredDebit 28188 rowFee:ℝ)≤531089048626 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6601 stageAt ceilingAt) 0 6025=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6601 stageAt ceilingAt), 6025

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6601
    stageAt ceilingAt 0 6025=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6601
    0 6025 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28600 28604 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=216) (j:=70) (start:=7689) (headCount:=6025) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28600 28604 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28600 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=216) (marks:=531089048626) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row216

namespace Row217

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row217-head.bin" 6029
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5540689, 284
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 284=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6029=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=284) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28192

private def rowFee : ℕ → ℕ := fees 28192 7693 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28604 28608 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208960641386 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208960641386 from fiveReceiptSum% 208960641386)

private theorem medium : middleWord rowFee=35920327513 := fiveReceiptSum% 35920327513

private theorem headCost : receiptPart 0 4493 headTerm=152733635827 := fiveMomentPart% 4493, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row217-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28192 rowFee≤531092603205 := by
  have middleCost : middleBudget words 512 28192 284≤7394915460 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28192 284≤126083083019 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28192) (d:=284) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28192) (d:=284) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28192) (a:=4493) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4493+j=7409+j+284 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4493+512+j=7921+j+284 by omega])
  have bound : (centeredDebit 28192 rowFee:ℝ)≤531092603205 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6597 stageAt ceilingAt) 0 6029=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6597 stageAt ceilingAt), 6029

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6597
    stageAt ceilingAt 0 6029=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6597
    0 6029 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28604 28608 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=217) (j:=71) (start:=7693) (headCount:=6029) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28604 28608 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28604 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=217) (marks:=531092603205) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row217

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
