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

namespace Row242

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row242-head.bin" 6129
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6205089, 384
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 384=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6129=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=384) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28292

private def rowFee : ℕ → ℕ := fees 28292 7793 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28704 28708 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209012938277 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209012938277 from fiveReceiptSum% 209012938277)

private theorem medium : middleWord rowFee=35930830257 := fiveReceiptSum% 35930830257

private theorem headCost : receiptPart 0 4593 headTerm=154229631625 := fiveMomentPart% 4593, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row242-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28292 rowFee≤531181148335 := by
  have middleCost : middleBudget words 512 28292 384≤7277155343 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28292 384≤124730592833 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28292) (d:=384) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28292) (d:=384) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28292) (a:=4593) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4593+j=7409+j+384 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4593+512+j=7921+j+384 by omega])
  have bound : (centeredDebit 28292 rowFee:ℝ)≤531181148335 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6497 stageAt ceilingAt) 0 6129=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6497 stageAt ceilingAt), 6129

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6497
    stageAt ceilingAt 0 6129=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6497
    0 6129 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28704 28708 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=242) (j:=96) (start:=7793) (headCount:=6129) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28704 28708 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28704 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=242) (marks:=531181148335) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row242

namespace Row243

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row243-head.bin" 6133
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6231717, 388
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 388=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6133=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=388) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28296

private def rowFee : ℕ → ℕ := fees 28296 7797 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28708 28712 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209015022454 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209015022454 from fiveReceiptSum% 209015022454)

private theorem medium : middleWord rowFee=35931248824 := fiveReceiptSum% 35931248824

private theorem headCost : receiptPart 0 4597 headTerm=154288904716 := fiveMomentPart% 4597, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row243-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28296 rowFee≤531184679509 := by
  have middleCost : middleBudget words 512 28296 388≤7272509628 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28296 388≤124676993887 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28296) (d:=388) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28296) (d:=388) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28296) (a:=4597) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4597+j=7409+j+388 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4597+512+j=7921+j+388 by omega])
  have bound : (centeredDebit 28296 rowFee:ℝ)≤531184679509 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6493 stageAt ceilingAt) 0 6133=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6493 stageAt ceilingAt), 6133

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6493
    stageAt ceilingAt 0 6133=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6493
    0 6133 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28708 28712 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=243) (j:=97) (start:=7797) (headCount:=6133) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28708 28712 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28708 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=243) (marks:=531184679509) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row243

namespace Row244

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row244-head.bin" 6137
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6258349, 392
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 392=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6137=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=392) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28300

private def rowFee : ℕ → ℕ := fees 28300 7801 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28712 28716 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209017106056 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209017106056 from fiveReceiptSum% 209017106056)

private theorem medium : middleWord rowFee=35931667272 := fiveReceiptSum% 35931667272

private theorem headCost : receiptPart 0 4601 headTerm=154348127410 := fiveMomentPart% 4601, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row244-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28300 rowFee≤531188202649 := by
  have middleCost : middleBudget words 512 28300 392≤7267868823 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28300 392≤124623433088 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28300) (d:=392) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28300) (d:=392) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28300) (a:=4601) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4601+j=7409+j+392 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4601+512+j=7921+j+392 by omega])
  have bound : (centeredDebit 28300 rowFee:ℝ)≤531188202649 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6489 stageAt ceilingAt) 0 6137=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6489 stageAt ceilingAt), 6137

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6489
    stageAt ceilingAt 0 6137=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6489
    0 6137 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28712 28716 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=244) (j:=98) (start:=7801) (headCount:=6137) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28712 28716 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28712 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=244) (marks:=531188202649) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row244

namespace Row245

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row245-head.bin" 6141
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6284985, 396
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 396=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6141=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=396) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28304

private def rowFee : ℕ → ℕ := fees 28304 7805 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28716 28720 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209019189056 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209019189056 from fiveReceiptSum% 209019189056)

private theorem medium : middleWord rowFee=35932085596 := fiveReceiptSum% 35932085596

private theorem headCost : receiptPart 0 4605 headTerm=154407309314 := fiveMomentPart% 4605, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row245-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28304 rowFee≤531191727280 := by
  have middleCost : middleBudget words 512 28304 396≤7263232917 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28304 396≤124569910397 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28304) (d:=396) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28304) (d:=396) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28304) (a:=4605) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4605+j=7409+j+396 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4605+512+j=7921+j+396 by omega])
  have bound : (centeredDebit 28304 rowFee:ℝ)≤531191727280 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6485 stageAt ceilingAt) 0 6141=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6485 stageAt ceilingAt), 6141

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6485
    stageAt ceilingAt 0 6141=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6485
    0 6141 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28716 28720 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=245) (j:=99) (start:=7805) (headCount:=6141) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28716 28720 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28716 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=245) (marks:=531191727280) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row245

namespace Row246

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row246-head.bin" 6145
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6311625, 400
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 400=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6145=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=400) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28308

private def rowFee : ℕ → ℕ := fees 28308 7809 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28720 28724 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209021271485 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209021271485 from fiveReceiptSum% 209021271485)

private theorem medium : middleWord rowFee=35932503813 := fiveReceiptSum% 35932503813

private theorem headCost : receiptPart 0 4609 headTerm=154466450559 := fiveMomentPart% 4609, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row246-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28308 rowFee≤531195253535 := by
  have middleCost : middleBudget words 512 28308 400≤7258601906 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28308 400≤124516425772 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28308) (d:=400) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28308) (d:=400) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28308) (a:=4609) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4609+j=7409+j+400 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4609+512+j=7921+j+400 by omega])
  have bound : (centeredDebit 28308 rowFee:ℝ)≤531195253535 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6481 stageAt ceilingAt) 0 6145=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6481 stageAt ceilingAt), 6145

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6481
    stageAt ceilingAt 0 6145=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6481
    0 6145 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28720 28724 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=246) (j:=100) (start:=7809) (headCount:=6145) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28720 28724 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28720 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=246) (marks:=531195253535) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row246

namespace Row247

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row247-head.bin" 6149
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6338269, 404
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 404=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6149=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=404) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28312

private def rowFee : ℕ → ℕ := fees 28312 7813 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28724 28728 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209023353332 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209023353332 from fiveReceiptSum% 209023353332)

private theorem medium : middleWord rowFee=35932921903 := fiveReceiptSum% 35932921903

private theorem headCost : receiptPart 0 4613 headTerm=154525550311 := fiveMomentPart% 4613, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row247-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28312 rowFee≤531198780500 := by
  have middleCost : middleBudget words 512 28312 404≤7253975780 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28312 404≤124462979174 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28312) (d:=404) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28312) (d:=404) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28312) (a:=4613) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4613+j=7409+j+404 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4613+512+j=7921+j+404 by omega])
  have bound : (centeredDebit 28312 rowFee:ℝ)≤531198780500 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6477 stageAt ceilingAt) 0 6149=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6477 stageAt ceilingAt), 6149

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6477
    stageAt ceilingAt 0 6149=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6477
    0 6149 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28724 28728 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=247) (j:=101) (start:=7813) (headCount:=6149) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28724 28728 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28724 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=247) (marks:=531198780500) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row247

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
