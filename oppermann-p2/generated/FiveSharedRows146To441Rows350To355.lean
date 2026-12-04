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

namespace Row350

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row350-head.bin" 6561
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9104025, 816
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 816=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6561=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=816) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28724

private def rowFee : ℕ → ℕ := fees 28724 8225 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29136 29140 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209234676519 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209234676519 from fiveReceiptSum% 209234676519)

private theorem medium : middleWord rowFee=35975361809 := fiveReceiptSum% 35975361809

private theorem headCost : receiptPart 0 5025 headTerm=160389310244 := fiveMomentPart% 5025, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row350-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28724 rowFee≤531556104817 := by
  have middleCost : middleBudget words 512 28724 816≤6802335115 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28724 816≤119154421130 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28724) (d:=816) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28724) (d:=816) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28724) (a:=5025) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5025+j=7409+j+816 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5025+512+j=7921+j+816 by omega])
  have bound : (centeredDebit 28724 rowFee:ℝ)≤531556104817 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6065 stageAt ceilingAt) 0 6561=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6065 stageAt ceilingAt), 6561

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6065
    stageAt ceilingAt 0 6561=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6065
    0 6561 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29136 29140 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=350) (j:=204) (start:=8225) (headCount:=6561) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29136 29140 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29136 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=350) (marks:=531556104817) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row350

namespace Row351

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row351-head.bin" 6565
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9131085, 820
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 820=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6565=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=820) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28728

private def rowFee : ℕ → ℕ := fees 28728 8229 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29140 29144 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209236698496 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209236698496 from fiveReceiptSum% 209236698496)

private theorem medium : middleWord rowFee=35975767878 := fiveReceiptSum% 35975767878

private theorem headCost : receiptPart 0 5029 headTerm=160444156494 := fiveMomentPart% 5029, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row351-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28728 rowFee≤531559523549 := by
  have middleCost : middleBudget words 512 28728 820≤6798179355 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28728 820≤119104721326 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28728) (d:=820) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28728) (d:=820) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28728) (a:=5029) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5029+j=7409+j+820 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5029+512+j=7921+j+820 by omega])
  have bound : (centeredDebit 28728 rowFee:ℝ)≤531559523549 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6061 stageAt ceilingAt) 0 6565=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6061 stageAt ceilingAt), 6565

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6061
    stageAt ceilingAt 0 6565=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6061
    0 6565 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29140 29144 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=351) (j:=205) (start:=8229) (headCount:=6565) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29140 29144 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29140 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=351) (marks:=531559523549) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row351

namespace Row352

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row352-head.bin" 6569
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9158149, 824
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 824=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6569=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=824) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28732

private def rowFee : ℕ → ℕ := fees 28732 8233 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29144 29148 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209238719895 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209238719895 from fiveReceiptSum% 209238719895)

private theorem medium : middleWord rowFee=35976173846 := fiveReceiptSum% 35976173846

private theorem headCost : receiptPart 0 5033 headTerm=160498957268 := fiveMomentPart% 5033, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row352-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28732 rowFee≤531562934435 := by
  have middleCost : middleBudget words 512 28732 824≤6794027779 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28732 824≤119055055647 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28732) (d:=824) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28732) (d:=824) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28732) (a:=5033) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5033+j=7409+j+824 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5033+512+j=7921+j+824 by omega])
  have bound : (centeredDebit 28732 rowFee:ℝ)≤531562934435 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6057 stageAt ceilingAt) 0 6569=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6057 stageAt ceilingAt), 6569

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6057
    stageAt ceilingAt 0 6569=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6057
    0 6569 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29144 29148 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=352) (j:=206) (start:=8233) (headCount:=6569) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29144 29148 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29144 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=352) (marks:=531562934435) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row352

namespace Row353

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row353-head.bin" 6573
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9185217, 828
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 828=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6573=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=828) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28736

private def rowFee : ℕ → ℕ := fees 28736 8237 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29148 29152 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209240740753 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209240740753 from fiveReceiptSum% 209240740753)

private theorem medium : middleWord rowFee=35976579688 := fiveReceiptSum% 35976579688

private theorem headCost : receiptPart 0 5037 headTerm=160553721944 := fiveMomentPart% 5037, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row353-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28736 rowFee≤531566346824 := by
  have middleCost : middleBudget words 512 28736 828≤6789880381 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28736 828≤119005424058 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28736) (d:=828) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28736) (d:=828) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28736) (a:=5037) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5037+j=7409+j+828 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5037+512+j=7921+j+828 by omega])
  have bound : (centeredDebit 28736 rowFee:ℝ)≤531566346824 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6053 stageAt ceilingAt) 0 6573=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6053 stageAt ceilingAt), 6573

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6053
    stageAt ceilingAt 0 6573=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6053
    0 6573 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29148 29152 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=353) (j:=207) (start:=8237) (headCount:=6573) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29148 29152 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29148 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=353) (marks:=531566346824) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row353

namespace Row354

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row354-head.bin" 6577
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9212289, 832
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 832=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6577=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=832) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28740

private def rowFee : ℕ → ℕ := fees 28740 8241 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29152 29156 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209242761008 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209242761008 from fiveReceiptSum% 209242761008)

private theorem medium : middleWord rowFee=35976985420 := fiveReceiptSum% 35976985420

private theorem headCost : receiptPart 0 5041 headTerm=160608450611 := fiveMomentPart% 5041, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row354-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28740 rowFee≤531569760717 := by
  have middleCost : middleBudget words 512 28740 832≤6785737154 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28740 832≤118955826524 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28740) (d:=832) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28740) (d:=832) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28740) (a:=5041) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5041+j=7409+j+832 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5041+512+j=7921+j+832 by omega])
  have bound : (centeredDebit 28740 rowFee:ℝ)≤531569760717 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6049 stageAt ceilingAt) 0 6577=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6049 stageAt ceilingAt), 6577

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6049
    stageAt ceilingAt 0 6577=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6049
    0 6577 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29152 29156 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=354) (j:=208) (start:=8241) (headCount:=6577) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29152 29156 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29152 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=354) (marks:=531569760717) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row354

namespace Row355

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row355-head.bin" 6581
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9239365, 836
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 836=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6581=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=836) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28744

private def rowFee : ℕ → ℕ := fees 28744 8245 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29156 29160 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209244780770 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209244780770 from fiveReceiptSum% 209244780770)

private theorem medium : middleWord rowFee=35977391039 := fiveReceiptSum% 35977391039

private theorem headCost : receiptPart 0 5045 headTerm=160663142547 := fiveMomentPart% 5045, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row355-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28744 rowFee≤531573175461 := by
  have middleCost : middleBudget words 512 28744 836≤6781598092 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28744 836≤118906263013 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28744) (d:=836) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28744) (d:=836) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28744) (a:=5045) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5045+j=7409+j+836 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5045+512+j=7921+j+836 by omega])
  have bound : (centeredDebit 28744 rowFee:ℝ)≤531573175461 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6045 stageAt ceilingAt) 0 6581=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6045 stageAt ceilingAt), 6581

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6045
    stageAt ceilingAt 0 6581=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6045
    0 6581 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29156 29160 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=355) (j:=209) (start:=8245) (headCount:=6581) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29156 29160 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29156 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=355) (marks:=531573175461) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row355

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
