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

namespace Row302

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row302-head.bin" 6369
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7809849, 624
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 624=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6369=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=624) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28532

private def rowFee : ℕ → ℕ := fees 28532 8033 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28944 28948 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209136955148 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209136955148 from fiveReceiptSum% 209136955148)

private theorem medium : middleWord rowFee=35955736483 := fiveReceiptSum% 35955736483

private theorem headCost : receiptPart 0 4833 headTerm=157710580633 := fiveMomentPart% 4833, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row302-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28532 rowFee≤531390954768 := by
  have middleCost : middleBudget words 512 28532 624≤7006852620 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28532 624≤121580829884 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28532) (d:=624) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28532) (d:=624) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28532) (a:=4833) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4833+j=7409+j+624 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4833+512+j=7921+j+624 by omega])
  have bound : (centeredDebit 28532 rowFee:ℝ)≤531390954768 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6257 stageAt ceilingAt) 0 6369=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6257 stageAt ceilingAt), 6369

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6257
    stageAt ceilingAt 0 6369=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6257
    0 6369 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28944 28948 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=302) (j:=156) (start:=8033) (headCount:=6369) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28944 28948 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28944 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=302) (marks:=531390954768) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row302

namespace Row303

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row303-head.bin" 6373
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7836717, 628
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 628=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6373=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=628) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28536

private def rowFee : ℕ → ℕ := fees 28536 8037 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28948 28952 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209139004426 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209139004426 from fiveReceiptSum% 209139004426)

private theorem medium : middleWord rowFee=35956148043 := fiveReceiptSum% 35956148043

private theorem headCost : receiptPart 0 4837 headTerm=157767331166 := fiveMomentPart% 4837, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row303-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28536 rowFee≤531394422975 := by
  have middleCost : middleBudget words 512 28536 628≤7002488725 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28536 628≤121529450615 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28536) (d:=628) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28536) (d:=628) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28536) (a:=4837) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4837+j=7409+j+628 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4837+512+j=7921+j+628 by omega])
  have bound : (centeredDebit 28536 rowFee:ℝ)≤531394422975 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6253 stageAt ceilingAt) 0 6373=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6253 stageAt ceilingAt), 6373

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6253
    stageAt ceilingAt 0 6373=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6253
    0 6373 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28948 28952 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=303) (j:=157) (start:=8037) (headCount:=6373) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28948 28952 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28948 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=303) (marks:=531394422975) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row303

namespace Row304

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row304-head.bin" 6377
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7863589, 632
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 632=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6377=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=632) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28540

private def rowFee : ℕ → ℕ := fees 28540 8041 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28952 28956 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209141053145 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209141053145 from fiveReceiptSum% 209141053145)

private theorem medium : middleWord rowFee=35956559486 := fiveReceiptSum% 35956559486

private theorem headCost : receiptPart 0 4841 headTerm=157824034021 := fiveMomentPart% 4841, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row304-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28540 rowFee≤531397883151 := by
  have middleCost : middleBudget words 512 28540 632≤6998129318 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28540 632≤121478107181 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28540) (d:=632) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28540) (d:=632) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28540) (a:=4841) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4841+j=7409+j+632 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4841+512+j=7921+j+632 by omega])
  have bound : (centeredDebit 28540 rowFee:ℝ)≤531397883151 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6249 stageAt ceilingAt) 0 6377=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6249 stageAt ceilingAt), 6377

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6249
    stageAt ceilingAt 0 6377=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6249
    0 6377 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28952 28956 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=304) (j:=158) (start:=8041) (headCount:=6377) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28952 28956 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28952 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=304) (marks:=531397883151) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row304

namespace Row305

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row305-head.bin" 6381
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7890465, 636
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 636=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6381=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=636) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28544

private def rowFee : ℕ → ℕ := fees 28544 8045 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28956 28960 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209143101246 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209143101246 from fiveReceiptSum% 209143101246)

private theorem medium : middleWord rowFee=35956970801 := fiveReceiptSum% 35956970801

private theorem headCost : receiptPart 0 4845 headTerm=157880698802 := fiveMomentPart% 4845, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row305-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28544 rowFee≤531401344788 := by
  have middleCost : middleBudget words 512 28544 636≤6993774391 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28544 636≤121426799548 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28544) (d:=636) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28544) (d:=636) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28544) (a:=4845) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4845+j=7409+j+636 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4845+512+j=7921+j+636 by omega])
  have bound : (centeredDebit 28544 rowFee:ℝ)≤531401344788 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6245 stageAt ceilingAt) 0 6381=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6245 stageAt ceilingAt), 6381

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6245
    stageAt ceilingAt 0 6381=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6245
    0 6381 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28956 28960 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=305) (j:=159) (start:=8045) (headCount:=6381) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28956 28960 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28956 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=305) (marks:=531401344788) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row305

namespace Row306

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row306-head.bin" 6385
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7917345, 640
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 640=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6385=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=640) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28548

private def rowFee : ℕ → ℕ := fees 28548 8049 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28960 28964 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209145148803 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209145148803 from fiveReceiptSum% 209145148803)

private theorem medium : middleWord rowFee=35957382009 := fiveReceiptSum% 35957382009

private theorem headCost : receiptPart 0 4849 headTerm=157937325633 := fiveMomentPart% 4849, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row306-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28548 rowFee≤531404808060 := by
  have middleCost : middleBudget words 512 28548 640≤6989423938 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28548 640≤121375527677 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28548) (d:=640) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28548) (d:=640) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28548) (a:=4849) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4849+j=7409+j+640 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4849+512+j=7921+j+640 by omega])
  have bound : (centeredDebit 28548 rowFee:ℝ)≤531404808060 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6241 stageAt ceilingAt) 0 6385=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6241 stageAt ceilingAt), 6385

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6241
    stageAt ceilingAt 0 6385=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6241
    0 6385 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28960 28964 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=306) (j:=160) (start:=8049) (headCount:=6385) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28960 28964 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28960 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=306) (marks:=531404808060) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row306

namespace Row307

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row307-head.bin" 6389
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7944229, 644
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 644=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6389=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=644) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28552

private def rowFee : ℕ → ℕ := fees 28552 8053 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28964 28968 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209147195786 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209147195786 from fiveReceiptSum% 209147195786)

private theorem medium : middleWord rowFee=35957793106 := fiveReceiptSum% 35957793106

private theorem headCost : receiptPart 0 4853 headTerm=157993913665 := fiveMomentPart% 4853, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row307-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28552 rowFee≤531408272041 := by
  have middleCost : middleBudget words 512 28552 644≤6985077952 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28552 644≤121324291532 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28552) (d:=644) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28552) (d:=644) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28552) (a:=4853) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4853+j=7409+j+644 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4853+512+j=7921+j+644 by omega])
  have bound : (centeredDebit 28552 rowFee:ℝ)≤531408272041 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6237 stageAt ceilingAt) 0 6389=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6237 stageAt ceilingAt), 6389

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6237
    stageAt ceilingAt 0 6389=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6237
    0 6389 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28964 28968 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=307) (j:=161) (start:=8053) (headCount:=6389) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28964 28968 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28964 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=307) (marks:=531408272041) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row307

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
