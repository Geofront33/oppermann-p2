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

namespace Row164

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row164-head.bin" 5817
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4140429, 72
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 72=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5817=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=72) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27980

private def rowFee : ℕ → ℕ := fees 27980 7481 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28392 28396 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208848535668 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208848535668 from fiveReceiptSum% 208848535668)

private theorem medium : middleWord rowFee=35897813426 := fiveReceiptSum% 35897813426

private theorem headCost : receiptPart 0 4281 headTerm=149459708789 := fiveMomentPart% 4281, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row164-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27980 rowFee≤530893580883 := by
  have middleCost : middleBudget words 512 27980 72≤7655280506 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27980 72≤129032242494 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27980) (d:=72) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27980) (d:=72) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27980) (a:=4281) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4281+j=7409+j+72 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4281+512+j=7921+j+72 by omega])
  have bound : (centeredDebit 27980 rowFee:ℝ)≤530893580883 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6809 stageAt ceilingAt) 0 5817=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6809 stageAt ceilingAt), 5817

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6809
    stageAt ceilingAt 0 5817=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6809
    0 5817 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28392 28396 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=164) (j:=18) (start:=7481) (headCount:=5817) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28392 28396 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28392 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=164) (marks:=530893580883) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row164

namespace Row165

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row165-head.bin" 5821
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4166745, 76
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 76=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5821=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=76) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27984

private def rowFee : ℕ → ℕ := fees 27984 7485 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28396 28400 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208850666603 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208850666603 from fiveReceiptSum% 208850666603)

private theorem medium : middleWord rowFee=35898241381 := fiveReceiptSum% 35898241381

private theorem headCost : receiptPart 0 4285 headTerm=149522924238 := fiveMomentPart% 4285, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row165-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27984 rowFee≤530897599286 := by
  have middleCost : middleBudget words 512 27984 76≤7650227738 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27984 76≤128975539326 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27984) (d:=76) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27984) (d:=76) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27984) (a:=4285) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4285+j=7409+j+76 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4285+512+j=7921+j+76 by omega])
  have bound : (centeredDebit 27984 rowFee:ℝ)≤530897599286 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6805 stageAt ceilingAt) 0 5821=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6805 stageAt ceilingAt), 5821

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6805
    stageAt ceilingAt 0 5821=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6805
    0 5821 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28396 28400 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=165) (j:=19) (start:=7485) (headCount:=5821) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28396 28400 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28396 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=165) (marks:=530897599286) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row165

namespace Row166

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row166-head.bin" 5825
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4193065, 80
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 80=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5825=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=80) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27988

private def rowFee : ℕ → ℕ := fees 27988 7489 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28400 28404 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208852796915 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208852796915 from fiveReceiptSum% 208852796915)

private theorem medium : middleWord rowFee=35898669207 := fiveReceiptSum% 35898669207

private theorem headCost : receiptPart 0 4289 headTerm=149586082427 := fiveMomentPart% 4289, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row166-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27988 rowFee≤530901606685 := by
  have middleCost : middleBudget words 512 27988 80≤7645180508 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27988 80≤128918877628 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27988) (d:=80) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27988) (d:=80) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27988) (a:=4289) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4289+j=7409+j+80 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4289+512+j=7921+j+80 by omega])
  have bound : (centeredDebit 27988 rowFee:ℝ)≤530901606685 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6801 stageAt ceilingAt) 0 5825=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6801 stageAt ceilingAt), 5825

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6801
    stageAt ceilingAt 0 5825=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6801
    0 5825 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28400 28404 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=166) (j:=20) (start:=7489) (headCount:=5825) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28400 28404 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28400 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=166) (marks:=530901606685) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row166

namespace Row167

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row167-head.bin" 5829
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4219389, 84
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 84=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5829=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=84) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27992

private def rowFee : ℕ → ℕ := fees 27992 7493 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28404 28408 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208854926601 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208854926601 from fiveReceiptSum% 208854926601)

private theorem medium : middleWord rowFee=35899096915 := fiveReceiptSum% 35899096915

private theorem headCost : receiptPart 0 4293 headTerm=149649183287 := fiveMomentPart% 4293, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row167-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27992 rowFee≤530905602963 := by
  have middleCost : middleBudget words 512 27992 84≤7640138807 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27992 84≤128862257353 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27992) (d:=84) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27992) (d:=84) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27992) (a:=4293) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4293+j=7409+j+84 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4293+512+j=7921+j+84 by omega])
  have bound : (centeredDebit 27992 rowFee:ℝ)≤530905602963 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6797 stageAt ceilingAt) 0 5829=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6797 stageAt ceilingAt), 5829

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6797
    stageAt ceilingAt 0 5829=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6797
    0 5829 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28404 28408 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=167) (j:=21) (start:=7493) (headCount:=5829) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28404 28408 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28404 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=167) (marks:=530905602963) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row167

namespace Row168

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row168-head.bin" 5833
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4245717, 88
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 88=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5833=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=88) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27996

private def rowFee : ℕ → ℕ := fees 27996 7497 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28408 28412 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208857055699 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208857055699 from fiveReceiptSum% 208857055699)

private theorem medium : middleWord rowFee=35899524505 := fiveReceiptSum% 35899524505

private theorem headCost : receiptPart 0 4297 headTerm=149712227033 := fiveMomentPart% 4297, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row168-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27996 rowFee≤530909588321 := by
  have middleCost : middleBudget words 512 27996 88≤7635102625 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27996 88≤128805678459 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27996) (d:=88) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27996) (d:=88) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27996) (a:=4297) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4297+j=7409+j+88 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4297+512+j=7921+j+88 by omega])
  have bound : (centeredDebit 27996 rowFee:ℝ)≤530909588321 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6793 stageAt ceilingAt) 0 5833=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6793 stageAt ceilingAt), 5833

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6793
    stageAt ceilingAt 0 5833=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6793
    0 5833 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28408 28412 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=168) (j:=22) (start:=7497) (headCount:=5833) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28408 28412 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28408 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=168) (marks:=530909588321) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row168

namespace Row169

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row169-head.bin" 5837
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4272049, 92
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 92=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5837=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=92) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28000

private def rowFee : ℕ → ℕ := fees 28000 7501 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28412 28416 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208859184192 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208859184192 from fiveReceiptSum% 208859184192)

private theorem medium : middleWord rowFee=35899951956 := fiveReceiptSum% 35899951956

private theorem headCost : receiptPart 0 4301 headTerm=149775213669 := fiveMomentPart% 4301, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row169-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28000 rowFee≤530913562672 := by
  have middleCost : middleBudget words 512 28000 92≤7630071956 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28000 92≤128749140899 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28000) (d:=92) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28000) (d:=92) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28000) (a:=4301) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4301+j=7409+j+92 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4301+512+j=7921+j+92 by omega])
  have bound : (centeredDebit 28000 rowFee:ℝ)≤530913562672 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6789 stageAt ceilingAt) 0 5837=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6789 stageAt ceilingAt), 5837

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6789
    stageAt ceilingAt 0 5837=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6789
    0 5837 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28412 28416 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=169) (j:=23) (start:=7501) (headCount:=5837) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28412 28416 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28412 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=169) (marks:=530913562672) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row169

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
