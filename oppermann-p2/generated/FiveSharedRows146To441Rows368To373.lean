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

namespace Row368

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row368-head.bin" 6633
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9591717, 888
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 888=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6633=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=888) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28796

private def rowFee : ℕ → ℕ := fees 28796 8297 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29208 29212 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209270986077 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209270986077 from fiveReceiptSum% 209270986077)

private theorem medium : middleWord rowFee=35982653836 := fiveReceiptSum% 35982653836

private theorem headCost : receiptPart 0 5097 headTerm=161370603962 := fiveMomentPart% 5097, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row368-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28796 rowFee≤531617428287 := by
  have middleCost : middleBudget words 512 28796 888≤6728166654 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28796 888≤118265017758 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28796) (d:=888) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28796) (d:=888) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28796) (a:=5097) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5097+j=7409+j+888 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5097+512+j=7921+j+888 by omega])
  have bound : (centeredDebit 28796 rowFee:ℝ)≤531617428287 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5993 stageAt ceilingAt) 0 6633=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5993 stageAt ceilingAt), 6633

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5993
    stageAt ceilingAt 0 6633=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5993
    0 6633 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29208 29212 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=368) (j:=222) (start:=8297) (headCount:=6633) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29208 29212 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29208 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=368) (marks:=531617428287) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row368

namespace Row369

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row369-head.bin" 6637
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9618849, 892
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 892=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6637=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=892) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28800

private def rowFee : ℕ → ℕ := fees 28800 8301 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29212 29216 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209272997968 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209272997968 from fiveReceiptSum% 209272997968)

private theorem medium : middleWord rowFee=35983057883 := fiveReceiptSum% 35983057883

private theorem headCost : receiptPart 0 5101 headTerm=161424756314 := fiveMomentPart% 5101, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row369-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28800 rowFee≤531620824417 := by
  have middleCost : middleBudget words 512 28800 892≤6724085287 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28800 892≤118215926965 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28800) (d:=892) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28800) (d:=892) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28800) (a:=5101) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5101+j=7409+j+892 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5101+512+j=7921+j+892 by omega])
  have bound : (centeredDebit 28800 rowFee:ℝ)≤531620824417 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5989 stageAt ceilingAt) 0 6637=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5989 stageAt ceilingAt), 6637

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5989
    stageAt ceilingAt 0 6637=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5989
    0 6637 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29212 29216 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=369) (j:=223) (start:=8301) (headCount:=6637) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29212 29216 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29212 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=369) (marks:=531620824417) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row369

namespace Row370

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row370-head.bin" 6641
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9645985, 896
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 896=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6641=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=896) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28804

private def rowFee : ℕ → ℕ := fees 28804 8305 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29216 29220 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209275009264 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209275009264 from fiveReceiptSum% 209275009264)

private theorem medium : middleWord rowFee=35983461815 := fiveReceiptSum% 35983461815

private theorem headCost : receiptPart 0 5105 headTerm=161478873310 := fiveMomentPart% 5105, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row370-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28804 rowFee≤531624222067 := by
  have middleCost : middleBudget words 512 28804 896≤6720007996 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28804 896≤118166869682 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28804) (d:=896) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28804) (d:=896) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28804) (a:=5105) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5105+j=7409+j+896 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5105+512+j=7921+j+896 by omega])
  have bound : (centeredDebit 28804 rowFee:ℝ)≤531624222067 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5985 stageAt ceilingAt) 0 6641=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5985 stageAt ceilingAt), 6641

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5985
    stageAt ceilingAt 0 6641=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5985
    0 6641 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29216 29220 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=370) (j:=224) (start:=8305) (headCount:=6641) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29216 29220 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29216 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=370) (marks:=531624222067) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row370

namespace Row371

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row371-head.bin" 6645
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9673125, 900
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 900=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6645=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=900) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28808

private def rowFee : ℕ → ℕ := fees 28808 8309 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29220 29224 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209277020020 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209277020020 from fiveReceiptSum% 209277020020)

private theorem medium : middleWord rowFee=35983865633 := fiveReceiptSum% 35983865633

private theorem headCost : receiptPart 0 5109 headTerm=161532954203 := fiveMomentPart% 5109, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row371-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28808 rowFee≤531627620511 := by
  have middleCost : middleBudget words 512 28808 900≤6715934777 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28808 900≤118117845878 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28808) (d:=900) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28808) (d:=900) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28808) (a:=5109) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5109+j=7409+j+900 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5109+512+j=7921+j+900 by omega])
  have bound : (centeredDebit 28808 rowFee:ℝ)≤531627620511 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5981 stageAt ceilingAt) 0 6645=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5981 stageAt ceilingAt), 6645

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5981
    stageAt ceilingAt 0 6645=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5981
    0 6645 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29220 29224 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=371) (j:=225) (start:=8309) (headCount:=6645) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29220 29224 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29220 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=371) (marks:=531627620511) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row371

namespace Row372

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row372-head.bin" 6649
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9700269, 904
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 904=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6649=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=904) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28812

private def rowFee : ℕ → ℕ := fees 28812 8313 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29224 29228 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209279030240 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209279030240 from fiveReceiptSum% 209279030240)

private theorem medium : middleWord rowFee=35984269343 := fiveReceiptSum% 35984269343

private theorem headCost : receiptPart 0 5113 headTerm=161586990458 := fiveMomentPart% 5113, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row372-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28812 rowFee≤531631011183 := by
  have middleCost : middleBudget words 512 28812 904≤6711865623 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28812 904≤118068855519 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28812) (d:=904) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28812) (d:=904) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28812) (a:=5113) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5113+j=7409+j+904 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5113+512+j=7921+j+904 by omega])
  have bound : (centeredDebit 28812 rowFee:ℝ)≤531631011183 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5977 stageAt ceilingAt) 0 6649=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5977 stageAt ceilingAt), 6649

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5977
    stageAt ceilingAt 0 6649=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5977
    0 6649 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29224 29228 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=372) (j:=226) (start:=8313) (headCount:=6649) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29224 29228 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29224 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=372) (marks:=531631011183) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row372

namespace Row373

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row373-head.bin" 6653
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9727417, 908
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 908=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6653=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=908) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28816

private def rowFee : ℕ → ℕ := fees 28816 8317 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29228 29232 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209281039852 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209281039852 from fiveReceiptSum% 209281039852)

private theorem medium : middleWord rowFee=35984672937 := fiveReceiptSum% 35984672937

private theorem headCost : receiptPart 0 5117 headTerm=161640991366 := fiveMomentPart% 5117, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row373-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28816 rowFee≤531634403254 := by
  have middleCost : middleBudget words 512 28816 908≤6707800529 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28816 908≤118019898570 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28816) (d:=908) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28816) (d:=908) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28816) (a:=5117) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5117+j=7409+j+908 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5117+512+j=7921+j+908 by omega])
  have bound : (centeredDebit 28816 rowFee:ℝ)≤531634403254 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5973 stageAt ceilingAt) 0 6653=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5973 stageAt ceilingAt), 6653

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5973
    stageAt ceilingAt 0 6653=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5973
    0 6653 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29228 29232 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=373) (j:=227) (start:=8317) (headCount:=6653) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29228 29232 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29228 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=373) (marks:=531634403254) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row373

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
