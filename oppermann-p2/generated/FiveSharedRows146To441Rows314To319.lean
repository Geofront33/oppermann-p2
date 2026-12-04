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

namespace Row314

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row314-head.bin" 6417
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8132529, 672
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 672=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6417=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=672) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28580

private def rowFee : ℕ → ℕ := fees 28580 8081 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28992 28996 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209161508588 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209161508588 from fiveReceiptSum% 209161508588)

private theorem medium : middleWord rowFee=35960667533 := fiveReceiptSum% 35960667533

private theorem headCost : receiptPart 0 4881 headTerm=158388872330 := fiveMomentPart% 4881, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row314-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28580 rowFee≤531432464809 := by
  have middleCost : middleBudget words 512 28580 672≤6954780579 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28580 672≤120966635779 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28580) (d:=672) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28580) (d:=672) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28580) (a:=4881) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4881+j=7409+j+672 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4881+512+j=7921+j+672 by omega])
  have bound : (centeredDebit 28580 rowFee:ℝ)≤531432464809 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6209 stageAt ceilingAt) 0 6417=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6209 stageAt ceilingAt), 6417

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6209
    stageAt ceilingAt 0 6417=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6209
    0 6417 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28992 28996 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=314) (j:=168) (start:=8081) (headCount:=6417) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28992 28996 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28992 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=314) (marks:=531432464809) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row314

namespace Row315

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row315-head.bin" 6421
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8159445, 676
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 676=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6421=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=676) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28584

private def rowFee : ℕ → ℕ := fees 28584 8085 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28996 29000 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209163550981 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209163550981 from fiveReceiptSum% 209163550981)

private theorem medium : middleWord rowFee=35961077707 := fiveReceiptSum% 35961077707

private theorem headCost : receiptPart 0 4885 headTerm=158445137604 := fiveMomentPart% 4885, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row315-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28584 rowFee≤531435920514 := by
  have middleCost : middleBudget words 512 28584 676≤6950470095 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28584 676≤120915684127 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28584) (d:=676) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28584) (d:=676) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28584) (a:=4885) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4885+j=7409+j+676 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4885+512+j=7921+j+676 by omega])
  have bound : (centeredDebit 28584 rowFee:ℝ)≤531435920514 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6205 stageAt ceilingAt) 0 6421=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6205 stageAt ceilingAt), 6421

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6205
    stageAt ceilingAt 0 6421=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6205
    0 6421 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28996 29000 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=315) (j:=169) (start:=8085) (headCount:=6421) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28996 29000 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28996 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=315) (marks:=531435920514) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row315

namespace Row316

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row316-head.bin" 6425
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8186365, 680
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 680=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6425=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=680) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28588

private def rowFee : ℕ → ℕ := fees 28588 8089 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29000 29004 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209165592831 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209165592831 from fiveReceiptSum% 209165592831)

private theorem medium : middleWord rowFee=35961487766 := fiveReceiptSum% 35961487766

private theorem headCost : receiptPart 0 4889 headTerm=158501355827 := fiveMomentPart% 4889, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row316-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28588 rowFee≤531439368317 := by
  have middleCost : middleBudget words 512 28588 680≤6946164020 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28588 680≤120864767873 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28588) (d:=680) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28588) (d:=680) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28588) (a:=4889) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4889+j=7409+j+680 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4889+512+j=7921+j+680 by omega])
  have bound : (centeredDebit 28588 rowFee:ℝ)≤531439368317 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6201 stageAt ceilingAt) 0 6425=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6201 stageAt ceilingAt), 6425

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6201
    stageAt ceilingAt 0 6425=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6201
    0 6425 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29000 29004 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=316) (j:=170) (start:=8089) (headCount:=6425) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29000 29004 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29000 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=316) (marks:=531439368317) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row316

namespace Row317

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row317-head.bin" 6429
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8213289, 684
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 684=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6429=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=684) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28592

private def rowFee : ℕ → ℕ := fees 28592 8093 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29004 29008 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209167634054 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209167634054 from fiveReceiptSum% 209167634054)

private theorem medium : middleWord rowFee=35961897709 := fiveReceiptSum% 35961897709

private theorem headCost : receiptPart 0 4893 headTerm=158557536431 := fiveMomentPart% 4893, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row317-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28592 rowFee≤531442817520 := by
  have middleCost : middleBudget words 512 28592 684≤6941862346 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28592 684≤120813886980 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28592) (d:=684) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28592) (d:=684) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28592) (a:=4893) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4893+j=7409+j+684 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4893+512+j=7921+j+684 by omega])
  have bound : (centeredDebit 28592 rowFee:ℝ)≤531442817520 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6197 stageAt ceilingAt) 0 6429=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6197 stageAt ceilingAt), 6429

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6197
    stageAt ceilingAt 0 6429=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6197
    0 6429 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29004 29008 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=317) (j:=171) (start:=8093) (headCount:=6429) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29004 29008 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29004 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=317) (marks:=531442817520) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row317

namespace Row318

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row318-head.bin" 6433
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8240217, 688
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 688=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6433=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=688) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28596

private def rowFee : ℕ → ℕ := fees 28596 8097 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29008 29012 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209169674770 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209169674770 from fiveReceiptSum% 209169674770)

private theorem medium : middleWord rowFee=35962307537 := fiveReceiptSum% 35962307537

private theorem headCost : receiptPart 0 4897 headTerm=158613679573 := fiveMomentPart% 4897, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row318-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28596 rowFee≤531446268361 := by
  have middleCost : middleBudget words 512 28596 688≤6937565068 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28596 688≤120763041413 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28596) (d:=688) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28596) (d:=688) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28596) (a:=4897) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4897+j=7409+j+688 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4897+512+j=7921+j+688 by omega])
  have bound : (centeredDebit 28596 rowFee:ℝ)≤531446268361 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6193 stageAt ceilingAt) 0 6433=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6193 stageAt ceilingAt), 6433

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6193
    stageAt ceilingAt 0 6433=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6193
    0 6433 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29008 29012 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=318) (j:=172) (start:=8097) (headCount:=6433) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29008 29012 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29008 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=318) (marks:=531446268361) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row318

namespace Row319

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row319-head.bin" 6437
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8267149, 692
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 692=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6437=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=692) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28600

private def rowFee : ℕ → ℕ := fees 28600 8101 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29012 29016 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209171714890 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209171714890 from fiveReceiptSum% 209171714890)

private theorem medium : middleWord rowFee=35962717257 := fiveReceiptSum% 35962717257

private theorem headCost : receiptPart 0 4901 headTerm=158669784488 := fiveMomentPart% 4901, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row319-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28600 rowFee≤531449719949 := by
  have middleCost : middleBudget words 512 28600 692≤6933272179 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28600 692≤120712231135 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28600) (d:=692) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28600) (d:=692) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28600) (a:=4901) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4901+j=7409+j+692 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4901+512+j=7921+j+692 by omega])
  have bound : (centeredDebit 28600 rowFee:ℝ)≤531449719949 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6189 stageAt ceilingAt) 0 6437=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6189 stageAt ceilingAt), 6437

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6189
    stageAt ceilingAt 0 6437=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6189
    0 6437 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29012 29016 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=319) (j:=173) (start:=8101) (headCount:=6437) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29012 29016 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29012 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=319) (marks:=531449719949) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row319

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
