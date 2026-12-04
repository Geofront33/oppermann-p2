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

namespace Row218

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row218-head.bin" 6033
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5567217, 288
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 288=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6033=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=288) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28196

private def rowFee : ℕ → ℕ := fees 28196 7697 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28608 28612 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208962740383 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208962740383 from fiveReceiptSum% 208962740383)

private theorem medium : middleWord rowFee=35920749050 := fiveReceiptSum% 35920749050

private theorem headCost : receiptPart 0 4497 headTerm=152794008132 := fiveMomentPart% 4497, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row218-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28196 rowFee≤531096159308 := by
  have middleCost : middleBudget words 512 28196 288≤7390144577 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28196 288≤126028517166 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28196) (d:=288) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28196) (d:=288) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28196) (a:=4497) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4497+j=7409+j+288 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4497+512+j=7921+j+288 by omega])
  have bound : (centeredDebit 28196 rowFee:ℝ)≤531096159308 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6593 stageAt ceilingAt) 0 6033=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6593 stageAt ceilingAt), 6033

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6593
    stageAt ceilingAt 0 6033=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6593
    0 6033 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28608 28612 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=218) (j:=72) (start:=7697) (headCount:=6033) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28608 28612 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28608 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=218) (marks:=531096159308) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row218

namespace Row219

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row219-head.bin" 6037
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5593749, 292
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 292=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6037=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=292) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28200

private def rowFee : ℕ → ℕ := fees 28200 7701 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28612 28616 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208964838775 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208964838775 from fiveReceiptSum% 208964838775)

private theorem medium : middleWord rowFee=35921170477 := fiveReceiptSum% 35921170477

private theorem headCost : receiptPart 0 4501 headTerm=152854337589 := fiveMomentPart% 4501, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row219-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28200 rowFee≤531099716117 := by
  have middleCost : middleBudget words 512 28200 292≤7385378793 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28200 292≤125973990483 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28200) (d:=292) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28200) (d:=292) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28200) (a:=4501) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4501+j=7409+j+292 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4501+512+j=7921+j+292 by omega])
  have bound : (centeredDebit 28200 rowFee:ℝ)≤531099716117 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6589 stageAt ceilingAt) 0 6037=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6589 stageAt ceilingAt), 6037

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6589
    stageAt ceilingAt 0 6037=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6589
    0 6037 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28612 28616 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=219) (j:=73) (start:=7701) (headCount:=6037) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28612 28616 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28612 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=219) (marks:=531099716117) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row219

namespace Row220

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row220-head.bin" 6041
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5620285, 296
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 296=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6041=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=296) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28204

private def rowFee : ℕ → ℕ := fees 28204 7705 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28616 28620 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208966936597 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208966936597 from fiveReceiptSum% 208966936597)

private theorem medium : middleWord rowFee=35921591778 := fiveReceiptSum% 35921591778

private theorem headCost : receiptPart 0 4505 headTerm=152914615445 := fiveMomentPart% 4505, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row220-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28204 rowFee≤531103264849 := by
  have middleCost : middleBudget words 512 28204 296≤7380618100 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28204 296≤125919502929 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28204) (d:=296) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28204) (d:=296) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28204) (a:=4505) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4505+j=7409+j+296 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4505+512+j=7921+j+296 by omega])
  have bound : (centeredDebit 28204 rowFee:ℝ)≤531103264849 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6585 stageAt ceilingAt) 0 6041=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6585 stageAt ceilingAt), 6041

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6585
    stageAt ceilingAt 0 6041=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6585
    0 6041 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28616 28620 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=220) (j:=74) (start:=7705) (headCount:=6041) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28616 28620 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28616 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=220) (marks:=531103264849) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row220

namespace Row221

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row221-head.bin" 6045
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5646825, 300
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 300=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6045=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=300) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28208

private def rowFee : ℕ → ℕ := fees 28208 7709 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28620 28624 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208969033774 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208969033774 from fiveReceiptSum% 208969033774)

private theorem medium : middleWord rowFee=35922012954 := fiveReceiptSum% 35922012954

private theorem headCost : receiptPart 0 4509 headTerm=152974851375 := fiveMomentPart% 4509, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row221-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28208 rowFee≤531106815056 := by
  have middleCost : middleBudget words 512 28208 300≤7375862490 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28208 300≤125865054463 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28208) (d:=300) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28208) (d:=300) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28208) (a:=4509) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4509+j=7409+j+300 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4509+512+j=7921+j+300 by omega])
  have bound : (centeredDebit 28208 rowFee:ℝ)≤531106815056 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6581 stageAt ceilingAt) 0 6045=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6581 stageAt ceilingAt), 6045

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6581
    stageAt ceilingAt 0 6045=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6581
    0 6045 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28620 28624 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=221) (j:=75) (start:=7709) (headCount:=6045) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28620 28624 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28620 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=221) (marks:=531106815056) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row221

namespace Row222

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row222-head.bin" 6049
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5673369, 304
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 304=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6049=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=304) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28212

private def rowFee : ℕ → ℕ := fees 28212 7713 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28624 28628 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208971130416 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208971130416 from fiveReceiptSum% 208971130416)

private theorem medium : middleWord rowFee=35922434019 := fiveReceiptSum% 35922434019

private theorem headCost : receiptPart 0 4513 headTerm=153035045436 := fiveMomentPart% 4513, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row222-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28212 rowFee≤531110366871 := by
  have middleCost : middleBudget words 512 28212 304≤7371111957 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28212 304≤125810645043 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28212) (d:=304) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28212) (d:=304) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28212) (a:=4513) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4513+j=7409+j+304 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4513+512+j=7921+j+304 by omega])
  have bound : (centeredDebit 28212 rowFee:ℝ)≤531110366871 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6577 stageAt ceilingAt) 0 6049=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6577 stageAt ceilingAt), 6049

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6577
    stageAt ceilingAt 0 6049=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6577
    0 6049 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28624 28628 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=222) (j:=76) (start:=7713) (headCount:=6049) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28624 28628 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28624 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=222) (marks:=531110366871) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row222

namespace Row223

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row223-head.bin" 6053
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5699917, 308
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 308=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6053=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=308) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28216

private def rowFee : ℕ → ℕ := fees 28216 7717 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28628 28632 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208973226452 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208973226452 from fiveReceiptSum% 208973226452)

private theorem medium : middleWord rowFee=35922854963 := fiveReceiptSum% 35922854963

private theorem headCost : receiptPart 0 4517 headTerm=153095196966 := fiveMomentPart% 4517, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row223-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28216 rowFee≤531113919499 := by
  have middleCost : middleBudget words 512 28216 308≤7366366491 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28216 308≤125756274627 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28216) (d:=308) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28216) (d:=308) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28216) (a:=4517) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4517+j=7409+j+308 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4517+512+j=7921+j+308 by omega])
  have bound : (centeredDebit 28216 rowFee:ℝ)≤531113919499 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6573 stageAt ceilingAt) 0 6053=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6573 stageAt ceilingAt), 6053

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6573
    stageAt ceilingAt 0 6053=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6573
    0 6053 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28628 28632 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=223) (j:=77) (start:=7717) (headCount:=6053) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28628 28632 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28628 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=223) (marks:=531113919499) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row223

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
