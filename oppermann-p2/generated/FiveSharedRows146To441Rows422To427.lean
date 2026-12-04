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

namespace Row422

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row422-head.bin" 6849
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11062569, 1104
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1104=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6849=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1104) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29012

private def rowFee : ℕ → ℕ := fees 29012 8513 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29424 29428 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209378833394 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209378833394 from fiveReceiptSum% 209378833394)

private theorem medium : middleWord rowFee=36004312768 := fiveReceiptSum% 36004312768

private theorem headCost : receiptPart 0 5313 headTerm=164241580113 := fiveMomentPart% 5313, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row422-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29012 rowFee≤531799442699 := by
  have middleCost : middleBudget words 512 29012 1104≤6513465737 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29012 1104≤115661250687 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29012) (d:=1104) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29012) (d:=1104) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29012) (a:=5313) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5313+j=7409+j+1104 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5313+512+j=7921+j+1104 by omega])
  have bound : (centeredDebit 29012 rowFee:ℝ)≤531799442699 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5777 stageAt ceilingAt) 0 6849=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5777 stageAt ceilingAt), 6849

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5777
    stageAt ceilingAt 0 6849=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5777
    0 6849 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29424 29428 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=422) (j:=276) (start:=8513) (headCount:=6849) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29424 29428 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29424 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=422) (marks:=531799442699) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row422

namespace Row423

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row423-head.bin" 6853
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11089917, 1108
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1108=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6853=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1108) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29016

private def rowFee : ℕ → ℕ := fees 29016 8517 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29428 29432 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209380815437 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209380815437 from fiveReceiptSum% 209380815437)

private theorem medium : middleWord rowFee=36004710818 := fiveReceiptSum% 36004710818

private theorem headCost : receiptPart 0 5317 headTerm=164293743832 := fiveMomentPart% 5317, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row423-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29016 rowFee≤531802789080 := by
  have middleCost : middleBudget words 512 29016 1108≤6509596449 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29016 1108≤115613922544 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29016) (d:=1108) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29016) (d:=1108) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29016) (a:=5317) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5317+j=7409+j+1108 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5317+512+j=7921+j+1108 by omega])
  have bound : (centeredDebit 29016 rowFee:ℝ)≤531802789080 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5773 stageAt ceilingAt) 0 6853=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5773 stageAt ceilingAt), 6853

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5773
    stageAt ceilingAt 0 6853=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5773
    0 6853 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29428 29432 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=423) (j:=277) (start:=8517) (headCount:=6853) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29428 29432 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29428 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=423) (marks:=531802789080) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row423

namespace Row424

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row424-head.bin" 6857
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11117269, 1112
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1112=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6857=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1112) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29020

private def rowFee : ℕ → ℕ := fees 29020 8521 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29432 29436 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209382796915 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209382796915 from fiveReceiptSum% 209382796915)

private theorem medium : middleWord rowFee=36005108757 := fiveReceiptSum% 36005108757

private theorem headCost : receiptPart 0 5321 headTerm=164345865033 := fiveMomentPart% 5321, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row424-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29020 rowFee≤531806127805 := by
  have middleCost : middleBudget words 512 29020 1112≤6505730939 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29020 1112≤115566626161 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29020) (d:=1112) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29020) (d:=1112) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29020) (a:=5321) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5321+j=7409+j+1112 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5321+512+j=7921+j+1112 by omega])
  have bound : (centeredDebit 29020 rowFee:ℝ)≤531806127805 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5769 stageAt ceilingAt) 0 6857=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5769 stageAt ceilingAt), 6857

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5769
    stageAt ceilingAt 0 6857=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5769
    0 6857 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29432 29436 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=424) (j:=278) (start:=8521) (headCount:=6857) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29432 29436 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29432 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=424) (marks:=531806127805) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row424

namespace Row425

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row425-head.bin" 6861
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11144625, 1116
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1116=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6861=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1116) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29024

private def rowFee : ℕ → ℕ := fees 29024 8525 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29436 29440 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209384777847 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209384777847 from fiveReceiptSum% 209384777847)

private theorem medium : middleWord rowFee=36005506589 := fiveReceiptSum% 36005506589

private theorem headCost : receiptPart 0 5325 headTerm=164397952833 := fiveMomentPart% 5325, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row425-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29024 rowFee≤531809467979 := by
  have middleCost : middleBudget words 512 29024 1116≤6501869202 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29024 1116≤115519361508 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29024) (d:=1116) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29024) (d:=1116) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29024) (a:=5325) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5325+j=7409+j+1116 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5325+512+j=7921+j+1116 by omega])
  have bound : (centeredDebit 29024 rowFee:ℝ)≤531809467979 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5765 stageAt ceilingAt) 0 6861=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5765 stageAt ceilingAt), 6861

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5765
    stageAt ceilingAt 0 6861=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5765
    0 6861 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29436 29440 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=425) (j:=279) (start:=8525) (headCount:=6861) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29436 29440 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29436 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=425) (marks:=531809467979) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row425

namespace Row426

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row426-head.bin" 6865
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11171985, 1120
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1120=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6865=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1120) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29028

private def rowFee : ℕ → ℕ := fees 29028 8529 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29440 29444 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209386758235 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209386758235 from fiveReceiptSum% 209386758235)

private theorem medium : middleWord rowFee=36005904313 := fiveReceiptSum% 36005904313

private theorem headCost : receiptPart 0 5329 headTerm=164450007312 := fiveMomentPart% 5329, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row426-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29028 rowFee≤531812809645 := by
  have middleCost : middleBudget words 512 29028 1120≤6498011231 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29028 1120≤115472128554 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29028) (d:=1120) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29028) (d:=1120) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29028) (a:=5329) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5329+j=7409+j+1120 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5329+512+j=7921+j+1120 by omega])
  have bound : (centeredDebit 29028 rowFee:ℝ)≤531812809645 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5761 stageAt ceilingAt) 0 6865=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5761 stageAt ceilingAt), 6865

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5761
    stageAt ceilingAt 0 6865=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5761
    0 6865 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29440 29444 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=426) (j:=280) (start:=8529) (headCount:=6865) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29440 29444 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29440 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=426) (marks:=531812809645) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row426

namespace Row427

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row427-head.bin" 6869
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11199349, 1124
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1124=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6869=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1124) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29032

private def rowFee : ℕ → ℕ := fees 29032 8533 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29444 29448 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209388738110 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209388738110 from fiveReceiptSum% 209388738110)

private theorem medium : middleWord rowFee=36006301921 := fiveReceiptSum% 36006301921

private theorem headCost : receiptPart 0 5333 headTerm=164502027779 := fiveMomentPart% 5333, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row427-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29032 rowFee≤531816152098 := by
  have middleCost : middleBudget words 512 29032 1124≤6494157021 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29032 1124≤115424927267 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29032) (d:=1124) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29032) (d:=1124) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29032) (a:=5333) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5333+j=7409+j+1124 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5333+512+j=7921+j+1124 by omega])
  have bound : (centeredDebit 29032 rowFee:ℝ)≤531816152098 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5757 stageAt ceilingAt) 0 6869=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5757 stageAt ceilingAt), 6869

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5757
    stageAt ceilingAt 0 6869=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5757
    0 6869 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29444 29448 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=427) (j:=281) (start:=8533) (headCount:=6869) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29444 29448 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29444 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=427) (marks:=531816152098) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row427

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
