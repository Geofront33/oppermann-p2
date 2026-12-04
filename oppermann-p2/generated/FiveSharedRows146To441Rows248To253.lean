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

namespace Row248

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row248-head.bin" 6153
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6364917, 408
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 408=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6153=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=408) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28316

private def rowFee : ℕ → ℕ := fees 28316 7817 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28728 28732 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209025434571 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209025434571 from fiveReceiptSum% 209025434571)

private theorem medium : middleWord rowFee=35933339875 := fiveReceiptSum% 35933339875

private theorem headCost : receiptPart 0 4617 headTerm=154584599811 := fiveMomentPart% 4617, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row248-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28316 rowFee≤531202299353 := by
  have middleCost : middleBudget words 512 28316 408≤7249354533 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28316 408≤124409570563 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28316) (d:=408) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28316) (d:=408) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28316) (a:=4617) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4617+j=7409+j+408 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4617+512+j=7921+j+408 by omega])
  have bound : (centeredDebit 28316 rowFee:ℝ)≤531202299353 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6473 stageAt ceilingAt) 0 6153=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6473 stageAt ceilingAt), 6153

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6473
    stageAt ceilingAt 0 6153=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6473
    0 6153 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28728 28732 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=248) (j:=102) (start:=7817) (headCount:=6153) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28728 28732 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28728 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=248) (marks:=531202299353) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row248

namespace Row249

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row249-head.bin" 6157
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6391569, 412
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 412=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6157=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=412) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28320

private def rowFee : ℕ → ℕ := fees 28320 7821 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28732 28736 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209027515210 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209027515210 from fiveReceiptSum% 209027515210)

private theorem medium : middleWord rowFee=35933757730 := fiveReceiptSum% 35933757730

private theorem headCost : receiptPart 0 4621 headTerm=154643608718 := fiveMomentPart% 4621, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row249-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28320 rowFee≤531205819715 := by
  have middleCost : middleBudget words 512 28320 412≤7244738158 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28320 412≤124356199899 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28320) (d:=412) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28320) (d:=412) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28320) (a:=4621) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4621+j=7409+j+412 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4621+512+j=7921+j+412 by omega])
  have bound : (centeredDebit 28320 rowFee:ℝ)≤531205819715 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6469 stageAt ceilingAt) 0 6157=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6469 stageAt ceilingAt), 6157

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6469
    stageAt ceilingAt 0 6157=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6469
    0 6157 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28732 28736 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=249) (j:=103) (start:=7821) (headCount:=6157) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28732 28736 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28732 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=249) (marks:=531205819715) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row249

namespace Row250

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row250-head.bin" 6161
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6418225, 416
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 416=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6161=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=416) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28324

private def rowFee : ℕ → ℕ := fees 28324 7825 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28736 28740 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209029595291 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209029595291 from fiveReceiptSum% 209029595291)

private theorem medium : middleWord rowFee=35934175473 := fiveReceiptSum% 35934175473

private theorem headCost : receiptPart 0 4625 headTerm=154702577129 := fiveMomentPart% 4625, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row250-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28324 rowFee≤531209341681 := by
  have middleCost : middleBudget words 512 28324 416≤7240126646 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28324 416≤124302867142 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28324) (d:=416) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28324) (d:=416) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28324) (a:=4625) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4625+j=7409+j+416 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4625+512+j=7921+j+416 by omega])
  have bound : (centeredDebit 28324 rowFee:ℝ)≤531209341681 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6465 stageAt ceilingAt) 0 6161=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6465 stageAt ceilingAt), 6161

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6465
    stageAt ceilingAt 0 6161=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6465
    0 6161 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28736 28740 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=250) (j:=104) (start:=7825) (headCount:=6161) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28736 28740 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28736 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=250) (marks:=531209341681) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row250

namespace Row251

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row251-head.bin" 6165
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6444885, 420
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 420=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6165=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=420) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28328

private def rowFee : ℕ → ℕ := fees 28328 7829 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28740 28744 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209031674757 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209031674757 from fiveReceiptSum% 209031674757)

private theorem medium : middleWord rowFee=35934593097 := fiveReceiptSum% 35934593097

private theorem headCost : receiptPart 0 4629 headTerm=154761504319 := fiveMomentPart% 4629, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row251-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28328 rowFee≤531212864415 := by
  have middleCost : middleBudget words 512 28328 420≤7235519990 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28328 420≤124249572252 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28328) (d:=420) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28328) (d:=420) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28328) (a:=4629) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4629+j=7409+j+420 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4629+512+j=7921+j+420 by omega])
  have bound : (centeredDebit 28328 rowFee:ℝ)≤531212864415 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6461 stageAt ceilingAt) 0 6165=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6461 stageAt ceilingAt), 6165

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6461
    stageAt ceilingAt 0 6165=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6461
    0 6165 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28740 28744 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=251) (j:=105) (start:=7829) (headCount:=6165) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28740 28744 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28740 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=251) (marks:=531212864415) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row251

namespace Row252

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row252-head.bin" 6169
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6471549, 424
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 424=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6169=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=424) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28332

private def rowFee : ℕ → ℕ := fees 28332 7833 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28744 28748 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209033753670 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209033753670 from fiveReceiptSum% 209033753670)

private theorem medium : middleWord rowFee=35935010596 := fiveReceiptSum% 35935010596

private theorem headCost : receiptPart 0 4633 headTerm=154820381441 := fiveMomentPart% 4633, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row252-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28332 rowFee≤531216379081 := by
  have middleCost : middleBudget words 512 28332 424≤7230918184 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28332 424≤124196315190 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28332) (d:=424) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28332) (d:=424) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28332) (a:=4633) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4633+j=7409+j+424 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4633+512+j=7921+j+424 by omega])
  have bound : (centeredDebit 28332 rowFee:ℝ)≤531216379081 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6457 stageAt ceilingAt) 0 6169=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6457 stageAt ceilingAt), 6169

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6457
    stageAt ceilingAt 0 6169=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6457
    0 6169 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28744 28748 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=252) (j:=106) (start:=7833) (headCount:=6169) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28744 28748 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28744 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=252) (marks:=531216379081) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row252

namespace Row253

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row253-head.bin" 6173
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6498217, 428
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 428=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6173=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=428) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28336

private def rowFee : ℕ → ℕ := fees 28336 7837 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28748 28752 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209035831964 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209035831964 from fiveReceiptSum% 209035831964)

private theorem medium : middleWord rowFee=35935427983 := fiveReceiptSum% 35935427983

private theorem headCost : receiptPart 0 4637 headTerm=154879218092 := fiveMomentPart% 4637, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row253-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28336 rowFee≤531219895174 := by
  have middleCost : middleBudget words 512 28336 428≤7226321220 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28336 428≤124143095915 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28336) (d:=428) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28336) (d:=428) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28336) (a:=4637) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4637+j=7409+j+428 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4637+512+j=7921+j+428 by omega])
  have bound : (centeredDebit 28336 rowFee:ℝ)≤531219895174 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6453 stageAt ceilingAt) 0 6173=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6453 stageAt ceilingAt), 6173

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6453
    stageAt ceilingAt 0 6173=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6453
    0 6173 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28748 28752 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=253) (j:=107) (start:=7837) (headCount:=6173) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28748 28752 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28748 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=253) (marks:=531219895174) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row253

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
