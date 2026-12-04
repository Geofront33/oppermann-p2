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

namespace Row194

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row194-head.bin" 5937
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4931649, 192
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 192=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5937=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=192) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28100

private def rowFee : ℕ → ℕ := fees 28100 7601 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28512 28516 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208912199490 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208912199490 from fiveReceiptSum% 208912199490)

private theorem medium : middleWord rowFee=35910598969 := fiveReceiptSum% 35910598969

private theorem headCost : receiptPart 0 4401 headTerm=151331638246 := fiveMomentPart% 4401, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row194-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28100 rowFee≤531009513613 := by
  have middleCost : middleBudget words 512 28100 192≤7506071401 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28100 192≤127349005507 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28100) (d:=192) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28100) (d:=192) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28100) (a:=4401) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4401+j=7409+j+192 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4401+512+j=7921+j+192 by omega])
  have bound : (centeredDebit 28100 rowFee:ℝ)≤531009513613 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6689 stageAt ceilingAt) 0 5937=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6689 stageAt ceilingAt), 5937

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6689
    stageAt ceilingAt 0 5937=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6689
    0 5937 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28512 28516 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=194) (j:=48) (start:=7601) (headCount:=5937) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28512 28516 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28512 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=194) (marks:=531009513613) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row194

namespace Row195

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row195-head.bin" 5941
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4958085, 196
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 196=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5941=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=196) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28104

private def rowFee : ℕ → ℕ := fees 28104 7605 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28516 28520 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208914312243 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208914312243 from fiveReceiptSum% 208914312243)

private theorem medium : middleWord rowFee=35911023278 := fiveReceiptSum% 35911023278

private theorem headCost : receiptPart 0 4405 headTerm=151393176995 := fiveMomentPart% 4405, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row195-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28104 rowFee≤531013220641 := by
  have middleCost : middleBudget words 512 28104 196≤7501181039 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28104 196≤127293527086 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28104) (d:=196) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28104) (d:=196) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28104) (a:=4405) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4405+j=7409+j+196 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4405+512+j=7921+j+196 by omega])
  have bound : (centeredDebit 28104 rowFee:ℝ)≤531013220641 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6685 stageAt ceilingAt) 0 5941=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6685 stageAt ceilingAt), 5941

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6685
    stageAt ceilingAt 0 5941=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6685
    0 5941 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28516 28520 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=195) (j:=49) (start:=7605) (headCount:=5941) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28516 28520 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28516 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=195) (marks:=531013220641) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row195

namespace Row196

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row196-head.bin" 5945
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4984525, 200
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 200=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5945=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=200) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28108

private def rowFee : ℕ → ℕ := fees 28108 7609 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28520 28524 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208916424422 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208916424422 from fiveReceiptSum% 208916424422)

private theorem medium : middleWord rowFee=35911447457 := fiveReceiptSum% 35911447457

private theorem headCost : receiptPart 0 4409 headTerm=151454661464 := fiveMomentPart% 4409, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row196-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28108 rowFee≤531016918116 := by
  have middleCost : middleBudget words 512 28108 200≤7496295961 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28108 200≤127238088812 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28108) (d:=200) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28108) (d:=200) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28108) (a:=4409) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4409+j=7409+j+200 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4409+512+j=7921+j+200 by omega])
  have bound : (centeredDebit 28108 rowFee:ℝ)≤531016918116 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6681 stageAt ceilingAt) 0 5945=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6681 stageAt ceilingAt), 5945

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6681
    stageAt ceilingAt 0 5945=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6681
    0 5945 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28520 28524 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=196) (j:=50) (start:=7609) (headCount:=5945) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28520 28524 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28520 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=196) (marks:=531016918116) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row196

namespace Row197

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row197-head.bin" 5949
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5010969, 204
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 204=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5949=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=204) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28112

private def rowFee : ℕ → ℕ := fees 28112 7613 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28524 28528 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208918535978 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208918535978 from fiveReceiptSum% 208918535978)

private theorem medium : middleWord rowFee=35911871520 := fiveReceiptSum% 35911871520

private theorem headCost : receiptPart 0 4413 headTerm=151516091646 := fiveMomentPart% 4413, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row197-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28112 rowFee≤531020605942 := by
  have middleCost : middleBudget words 512 28112 204≤7491416158 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28112 204≤127182690640 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28112) (d:=204) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28112) (d:=204) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28112) (a:=4413) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4413+j=7409+j+204 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4413+512+j=7921+j+204 by omega])
  have bound : (centeredDebit 28112 rowFee:ℝ)≤531020605942 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6677 stageAt ceilingAt) 0 5949=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6677 stageAt ceilingAt), 5949

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6677
    stageAt ceilingAt 0 5949=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6677
    0 5949 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28524 28528 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=197) (j:=51) (start:=7613) (headCount:=5949) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28524 28528 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28524 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=197) (marks:=531020605942) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row197

namespace Row198

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row198-head.bin" 5953
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5037417, 208
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 208=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5953=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=208) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28116

private def rowFee : ℕ → ℕ := fees 28116 7617 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28528 28532 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208920646942 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208920646942 from fiveReceiptSum% 208920646942)

private theorem medium : middleWord rowFee=35912295466 := fiveReceiptSum% 35912295466

private theorem headCost : receiptPart 0 4417 headTerm=151577467619 := fiveMomentPart% 4417, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row198-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28116 rowFee≤531024284177 := by
  have middleCost : middleBudget words 512 28116 208≤7486541622 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28116 208≤127127332528 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28116) (d:=208) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28116) (d:=208) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28116) (a:=4417) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4417+j=7409+j+208 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4417+512+j=7921+j+208 by omega])
  have bound : (centeredDebit 28116 rowFee:ℝ)≤531024284177 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6673 stageAt ceilingAt) 0 5953=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6673 stageAt ceilingAt), 5953

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6673
    stageAt ceilingAt 0 5953=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6673
    0 5953 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28528 28532 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=198) (j:=52) (start:=7617) (headCount:=5953) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28528 28532 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28528 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=198) (marks:=531024284177) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row198

namespace Row199

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row199-head.bin" 5957
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5063869, 212
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 212=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5957=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=212) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28120

private def rowFee : ℕ → ℕ := fees 28120 7621 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28532 28536 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208922757288 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208922757288 from fiveReceiptSum% 208922757288)

private theorem medium : middleWord rowFee=35912719286 := fiveReceiptSum% 35912719286

private theorem headCost : receiptPart 0 4421 headTerm=151638789483 := fiveMomentPart% 4421, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row199-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28120 rowFee≤531027952837 := by
  have middleCost : middleBudget words 512 28120 212≤7481672346 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28120 212≤127072014434 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28120) (d:=212) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28120) (d:=212) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28120) (a:=4421) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4421+j=7409+j+212 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4421+512+j=7921+j+212 by omega])
  have bound : (centeredDebit 28120 rowFee:ℝ)≤531027952837 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6669 stageAt ceilingAt) 0 5957=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6669 stageAt ceilingAt), 5957

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6669
    stageAt ceilingAt 0 5957=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6669
    0 5957 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28532 28536 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=199) (j:=53) (start:=7621) (headCount:=5957) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28532 28536 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28532 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=199) (marks:=531027952837) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row199

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
