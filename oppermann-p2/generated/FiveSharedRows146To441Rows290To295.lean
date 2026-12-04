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

namespace Row290

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row290-head.bin" 6321
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7487745, 576
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 576=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6321=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=576) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28484

private def rowFee : ℕ → ℕ := fees 28484 7985 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28896 28900 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209112318980 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209112318980 from fiveReceiptSum% 209112318980)

private theorem medium : middleWord rowFee=35950788812 := fiveReceiptSum% 35950788812

private theorem headCost : receiptPart 0 4785 headTerm=157026425948 := fiveMomentPart% 4785, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row290-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28484 rowFee≤531349295369 := by
  have middleCost : middleBudget words 512 28484 576≤7059571761 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28484 576≤122200189868 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28484) (d:=576) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28484) (d:=576) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28484) (a:=4785) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4785+j=7409+j+576 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4785+512+j=7921+j+576 by omega])
  have bound : (centeredDebit 28484 rowFee:ℝ)≤531349295369 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6305 stageAt ceilingAt) 0 6321=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6305 stageAt ceilingAt), 6321

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6305
    stageAt ceilingAt 0 6321=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6305
    0 6321 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28896 28900 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=290) (j:=144) (start:=7985) (headCount:=6321) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28896 28900 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28896 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=290) (marks:=531349295369) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row290

namespace Row291

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row291-head.bin" 6325
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7514565, 580
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 580=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6325=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=580) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28488

private def rowFee : ℕ → ℕ := fees 28488 7989 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28900 28904 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209114375166 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209114375166 from fiveReceiptSum% 209114375166)

private theorem medium : middleWord rowFee=35951201758 := fiveReceiptSum% 35951201758

private theorem headCost : receiptPart 0 4789 headTerm=157083667871 := fiveMomentPart% 4789, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row291-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28488 rowFee≤531352775963 := by
  have middleCost : middleBudget words 512 28488 580≤7055153503 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28488 580≤122148377665 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28488) (d:=580) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28488) (d:=580) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28488) (a:=4789) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4789+j=7409+j+580 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4789+512+j=7921+j+580 by omega])
  have bound : (centeredDebit 28488 rowFee:ℝ)≤531352775963 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6301 stageAt ceilingAt) 0 6325=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6301 stageAt ceilingAt), 6325

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6301
    stageAt ceilingAt 0 6325=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6301
    0 6325 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28900 28904 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=291) (j:=145) (start:=7989) (headCount:=6325) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28900 28904 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28900 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=291) (marks:=531352775963) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row291

namespace Row292

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row292-head.bin" 6329
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7541389, 584
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 584=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6329=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=584) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28492

private def rowFee : ℕ → ℕ := fees 28492 7993 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28904 28908 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209116430755 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209116430755 from fiveReceiptSum% 209116430755)

private theorem medium : middleWord rowFee=35951614582 := fiveReceiptSum% 35951614582

private theorem headCost : receiptPart 0 4793 headTerm=157140861700 := fiveMomentPart% 4793, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row292-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28492 rowFee≤531356248594 := by
  have middleCost : middleBudget words 512 28492 584≤7050739812 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28492 584≤122096601745 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28492) (d:=584) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28492) (d:=584) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28492) (a:=4793) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4793+j=7409+j+584 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4793+512+j=7921+j+584 by omega])
  have bound : (centeredDebit 28492 rowFee:ℝ)≤531356248594 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6297 stageAt ceilingAt) 0 6329=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6297 stageAt ceilingAt), 6329

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6297
    stageAt ceilingAt 0 6329=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6297
    0 6329 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28904 28908 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=292) (j:=146) (start:=7993) (headCount:=6329) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28904 28908 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28904 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=292) (marks:=531356248594) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row292

namespace Row293

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row293-head.bin" 6333
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7568217, 588
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 588=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6333=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=588) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28496

private def rowFee : ℕ → ℕ := fees 28496 7997 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28908 28912 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209118485799 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209118485799 from fiveReceiptSum% 209118485799)

private theorem medium : middleWord rowFee=35952027296 := fiveReceiptSum% 35952027296

private theorem headCost : receiptPart 0 4797 headTerm=157198016946 := fiveMomentPart% 4797, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row293-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28496 rowFee≤531359722792 := by
  have middleCost : middleBudget words 512 28496 588≤7046330681 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28496 588≤122044862070 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28496) (d:=588) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28496) (d:=588) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28496) (a:=4797) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4797+j=7409+j+588 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4797+512+j=7921+j+588 by omega])
  have bound : (centeredDebit 28496 rowFee:ℝ)≤531359722792 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6293 stageAt ceilingAt) 0 6333=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6293 stageAt ceilingAt), 6333

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6293
    stageAt ceilingAt 0 6333=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6293
    0 6333 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28908 28912 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=293) (j:=147) (start:=7997) (headCount:=6333) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28908 28912 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28908 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=293) (marks:=531359722792) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row293

namespace Row294

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row294-head.bin" 6337
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7595049, 592
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 592=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6337=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=592) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28500

private def rowFee : ℕ → ℕ := fees 28500 8001 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28912 28916 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209120540252 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209120540252 from fiveReceiptSum% 209120540252)

private theorem medium : middleWord rowFee=35952439890 := fiveReceiptSum% 35952439890

private theorem headCost : receiptPart 0 4801 headTerm=157255133640 := fiveMomentPart% 4801, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row294-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28500 rowFee≤531363198489 := by
  have middleCost : middleBudget words 512 28500 592≤7041926104 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28500 592≤121993158603 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28500) (d:=592) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28500) (d:=592) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28500) (a:=4801) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4801+j=7409+j+592 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4801+512+j=7921+j+592 by omega])
  have bound : (centeredDebit 28500 rowFee:ℝ)≤531363198489 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6289 stageAt ceilingAt) 0 6337=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6289 stageAt ceilingAt), 6337

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6289
    stageAt ceilingAt 0 6337=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6289
    0 6337 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28912 28916 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=294) (j:=148) (start:=8001) (headCount:=6337) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28912 28916 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28912 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=294) (marks:=531363198489) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row294

namespace Row295

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row295-head.bin" 6341
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7621885, 596
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 596=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6341=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=596) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28504

private def rowFee : ℕ → ℕ := fees 28504 8005 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28916 28920 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209122594135 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209122594135 from fiveReceiptSum% 209122594135)

private theorem medium : middleWord rowFee=35952852369 := fiveReceiptSum% 35952852369

private theorem headCost : receiptPart 0 4805 headTerm=157312211062 := fiveMomentPart% 4805, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row295-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28504 rowFee≤531366674947 := by
  have middleCost : middleBudget words 512 28504 596≤7037526074 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28504 596≤121941491307 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28504) (d:=596) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28504) (d:=596) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28504) (a:=4805) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4805+j=7409+j+596 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4805+512+j=7921+j+596 by omega])
  have bound : (centeredDebit 28504 rowFee:ℝ)≤531366674947 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6285 stageAt ceilingAt) 0 6341=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6285 stageAt ceilingAt), 6341

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6285
    stageAt ceilingAt 0 6341=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6285
    0 6341 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28916 28920 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=295) (j:=149) (start:=8005) (headCount:=6341) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28916 28920 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28916 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=295) (marks:=531366674947) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row295

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
