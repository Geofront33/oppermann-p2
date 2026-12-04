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

namespace Row332

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row332-head.bin" 6489
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8617629, 744
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 744=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6489=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=744) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28652

private def rowFee : ℕ → ℕ := fees 28652 8153 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29064 29068 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209198184490 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209198184490 from fiveReceiptSum% 209198184490)

private theorem medium : middleWord rowFee=35968033140 := fiveReceiptSum% 35968033140

private theorem headCost : receiptPart 0 4953 headTerm=159395479389 := fiveMomentPart% 4953, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row332-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28652 rowFee≤531494450641 := by
  have middleCost : middleBudget words 512 28652 744≤6877861133 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28652 744≤120054892489 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28652) (d:=744) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28652) (d:=744) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28652) (a:=4953) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4953+j=7409+j+744 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4953+512+j=7921+j+744 by omega])
  have bound : (centeredDebit 28652 rowFee:ℝ)≤531494450641 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6137 stageAt ceilingAt) 0 6489=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6137 stageAt ceilingAt), 6489

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6137
    stageAt ceilingAt 0 6489=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6137
    0 6489 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29064 29068 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=332) (j:=186) (start:=8153) (headCount:=6489) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29064 29068 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29064 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=332) (marks:=531494450641) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row332

namespace Row333

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row333-head.bin" 6493
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8644617, 748
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 748=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6493=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=748) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28656

private def rowFee : ℕ → ℕ := fees 28656 8157 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29068 29072 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209200216629 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209200216629 from fiveReceiptSum% 209200216629)

private theorem medium : middleWord rowFee=35968441252 := fiveReceiptSum% 35968441252

private theorem headCost : receiptPart 0 4957 headTerm=159451024005 := fiveMomentPart% 4957, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row333-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28656 rowFee≤531497883403 := by
  have middleCost : middleBudget words 512 28656 748≤6873629024 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28656 748≤120004572493 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28656) (d:=748) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28656) (d:=748) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28656) (a:=4957) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4957+j=7409+j+748 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4957+512+j=7921+j+748 by omega])
  have bound : (centeredDebit 28656 rowFee:ℝ)≤531497883403 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6133 stageAt ceilingAt) 0 6493=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6133 stageAt ceilingAt), 6493

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6133
    stageAt ceilingAt 0 6493=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6133
    0 6493 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29068 29072 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=333) (j:=187) (start:=8157) (headCount:=6493) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29068 29072 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29068 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=333) (marks:=531497883403) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row333

namespace Row334

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row334-head.bin" 6497
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8671609, 752
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 752=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6497=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=752) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28660

private def rowFee : ℕ → ℕ := fees 28660 8161 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29072 29076 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209202248230 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209202248230 from fiveReceiptSum% 209202248230)

private theorem medium : middleWord rowFee=35968849252 := fiveReceiptSum% 35968849252

private theorem headCost : receiptPart 0 4961 headTerm=159506531860 := fiveMomentPart% 4961, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row334-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28660 rowFee≤531501317802 := by
  have middleCost : middleBudget words 512 28660 752≤6869401209 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28660 752≤119954287251 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28660) (d:=752) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28660) (d:=752) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28660) (a:=4961) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4961+j=7409+j+752 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4961+512+j=7921+j+752 by omega])
  have bound : (centeredDebit 28660 rowFee:ℝ)≤531501317802 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6129 stageAt ceilingAt) 0 6497=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6129 stageAt ceilingAt), 6497

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6129
    stageAt ceilingAt 0 6497=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6129
    0 6497 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29072 29076 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=334) (j:=188) (start:=8161) (headCount:=6497) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29072 29076 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29072 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=334) (marks:=531501317802) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row334

namespace Row335

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row335-head.bin" 6501
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8698605, 756
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 756=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6501=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=756) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28664

private def rowFee : ℕ → ℕ := fees 28664 8165 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29076 29080 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209204279214 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209204279214 from fiveReceiptSum% 209204279214)

private theorem medium : middleWord rowFee=35969257137 := fiveReceiptSum% 35969257137

private theorem headCost : receiptPart 0 4965 headTerm=159562002088 := fiveMomentPart% 4965, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row335-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28664 rowFee≤531504752848 := by
  have middleCost : middleBudget words 512 28664 756≤6865177682 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28664 756≤119904036727 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28664) (d:=756) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28664) (d:=756) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28664) (a:=4965) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4965+j=7409+j+756 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4965+512+j=7921+j+756 by omega])
  have bound : (centeredDebit 28664 rowFee:ℝ)≤531504752848 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6125 stageAt ceilingAt) 0 6501=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6125 stageAt ceilingAt), 6501

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6125
    stageAt ceilingAt 0 6501=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6125
    0 6501 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29076 29080 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=335) (j:=189) (start:=8165) (headCount:=6501) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29076 29080 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29076 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=335) (marks:=531504752848) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row335

namespace Row336

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row336-head.bin" 6505
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8725605, 760
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 760=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6505=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=760) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28668

private def rowFee : ℕ → ℕ := fees 28668 8169 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29080 29084 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209206309669 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209206309669 from fiveReceiptSum% 209206309669)

private theorem medium : middleWord rowFee=35969664912 := fiveReceiptSum% 35969664912

private theorem headCost : receiptPart 0 4969 headTerm=159617426166 := fiveMomentPart% 4969, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row336-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28668 rowFee≤531508180069 := by
  have middleCost : middleBudget words 512 28668 760≤6860958436 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28668 760≤119853820886 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28668) (d:=760) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28668) (d:=760) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28668) (a:=4969) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4969+j=7409+j+760 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4969+512+j=7921+j+760 by omega])
  have bound : (centeredDebit 28668 rowFee:ℝ)≤531508180069 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6121 stageAt ceilingAt) 0 6505=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6121 stageAt ceilingAt), 6505

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6121
    stageAt ceilingAt 0 6505=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6121
    0 6505 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29080 29084 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=336) (j:=190) (start:=8169) (headCount:=6505) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29080 29084 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29080 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=336) (marks:=531508180069) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row336

namespace Row337

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row337-head.bin" 6509
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8752609, 764
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 764=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6509=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=764) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28672

private def rowFee : ℕ → ℕ := fees 28672 8173 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29084 29088 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209208339547 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209208339547 from fiveReceiptSum% 209208339547)

private theorem medium : middleWord rowFee=35970072570 := fiveReceiptSum% 35970072570

private theorem headCost : receiptPart 0 4973 headTerm=159672813505 := fiveMomentPart% 4973, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row337-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28672 rowFee≤531511608779 := by
  have middleCost : middleBudget words 512 28672 764≤6856743466 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28672 764≤119803639691 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28672) (d:=764) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28672) (d:=764) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28672) (a:=4973) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4973+j=7409+j+764 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4973+512+j=7921+j+764 by omega])
  have bound : (centeredDebit 28672 rowFee:ℝ)≤531511608779 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6117 stageAt ceilingAt) 0 6509=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6117 stageAt ceilingAt), 6509

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6117
    stageAt ceilingAt 0 6509=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6117
    0 6509 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29084 29088 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=337) (j:=191) (start:=8173) (headCount:=6509) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29084 29088 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29084 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=337) (marks:=531511608779) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row337

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
