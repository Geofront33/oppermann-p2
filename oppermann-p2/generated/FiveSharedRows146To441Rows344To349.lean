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

namespace Row344

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row344-head.bin" 6537
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8941749, 792
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 792=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6537=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=792) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28700

private def rowFee : ℕ → ℕ := fees 28700 8201 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29112 29116 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209222532858 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209222532858 from fiveReceiptSum% 209222532858)

private theorem medium : middleWord rowFee=35972923004 := fiveReceiptSum% 35972923004

private theorem headCost : receiptPart 0 5001 headTerm=160059437756 := fiveMomentPart% 5001, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row344-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28700 rowFee≤531535589993 := by
  have middleCost : middleBudget words 512 28700 792≤6827357868 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28700 792≤119453338507 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28700) (d:=792) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28700) (d:=792) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28700) (a:=5001) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5001+j=7409+j+792 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5001+512+j=7921+j+792 by omega])
  have bound : (centeredDebit 28700 rowFee:ℝ)≤531535589993 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6089 stageAt ceilingAt) 0 6537=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6089 stageAt ceilingAt), 6537

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6089
    stageAt ceilingAt 0 6537=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6089
    0 6537 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29112 29116 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=344) (j:=198) (start:=8201) (headCount:=6537) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29112 29116 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29112 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=344) (marks:=531535589993) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row344

namespace Row345

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row345-head.bin" 6541
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8968785, 796
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 796=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6541=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=796) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28704

private def rowFee : ℕ → ℕ := fees 28704 8205 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29116 29120 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209224558222 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209224558222 from fiveReceiptSum% 209224558222)

private theorem medium : middleWord rowFee=35973329758 := fiveReceiptSum% 35973329758

private theorem headCost : receiptPart 0 5005 headTerm=160114512402 := fiveMomentPart% 5005, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row345-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28704 rowFee≤531539010491 := by
  have middleCost : middleBudget words 512 28704 796≤6823176880 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28704 796≤119403433229 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28704) (d:=796) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28704) (d:=796) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28704) (a:=5005) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5005+j=7409+j+796 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5005+512+j=7921+j+796 by omega])
  have bound : (centeredDebit 28704 rowFee:ℝ)≤531539010491 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6085 stageAt ceilingAt) 0 6541=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6085 stageAt ceilingAt), 6541

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6085
    stageAt ceilingAt 0 6541=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6085
    0 6541 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29116 29120 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=345) (j:=199) (start:=8205) (headCount:=6541) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29116 29120 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29116 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=345) (marks:=531539010491) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row345

namespace Row346

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row346-head.bin" 6545
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8995825, 800
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 800=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6545=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=800) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28708

private def rowFee : ℕ → ℕ := fees 28708 8209 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29120 29124 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209226583009 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209226583009 from fiveReceiptSum% 209226583009)

private theorem medium : middleWord rowFee=35973736393 := fiveReceiptSum% 35973736393

private theorem headCost : receiptPart 0 5009 headTerm=160169550738 := fiveMomentPart% 5009, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row346-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28708 rowFee≤531542432534 := by
  have middleCost : middleBudget words 512 28708 800≤6819000111 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28708 800≤119353562283 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28708) (d:=800) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28708) (d:=800) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28708) (a:=5009) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5009+j=7409+j+800 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5009+512+j=7921+j+800 by omega])
  have bound : (centeredDebit 28708 rowFee:ℝ)≤531542432534 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6081 stageAt ceilingAt) 0 6545=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6081 stageAt ceilingAt), 6545

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6081
    stageAt ceilingAt 0 6545=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6081
    0 6545 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29120 29124 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=346) (j:=200) (start:=8209) (headCount:=6545) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29120 29124 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29120 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=346) (marks:=531542432534) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row346

namespace Row347

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row347-head.bin" 6549
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9022869, 804
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 804=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6549=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=804) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28712

private def rowFee : ℕ → ℕ := fees 28712 8213 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29124 29128 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209228607220 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209228607220 from fiveReceiptSum% 209228607220)

private theorem medium : middleWord rowFee=35974142920 := fiveReceiptSum% 35974142920

private theorem headCost : receiptPart 0 5013 headTerm=160224552076 := fiveMomentPart% 5013, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row347-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28712 rowFee≤531545855407 := by
  have middleCost : middleBudget words 512 28712 804≤6814827556 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28712 804≤119303725635 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28712) (d:=804) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28712) (d:=804) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28712) (a:=5013) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5013+j=7409+j+804 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5013+512+j=7921+j+804 by omega])
  have bound : (centeredDebit 28712 rowFee:ℝ)≤531545855407 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6077 stageAt ceilingAt) 0 6549=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6077 stageAt ceilingAt), 6549

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6077
    stageAt ceilingAt 0 6549=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6077
    0 6549 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29124 29128 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=347) (j:=201) (start:=8213) (headCount:=6549) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29124 29128 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29124 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=347) (marks:=531545855407) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row347

namespace Row348

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row348-head.bin" 6553
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9049917, 808
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 808=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6553=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=808) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28716

private def rowFee : ℕ → ℕ := fees 28716 8217 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29128 29132 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209230630887 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209230630887 from fiveReceiptSum% 209230630887)

private theorem medium : middleWord rowFee=35974549328 := fiveReceiptSum% 35974549328

private theorem headCost : receiptPart 0 5017 headTerm=160279507672 := fiveMomentPart% 5017, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row348-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28716 rowFee≤531549270346 := by
  have middleCost : middleBudget words 512 28716 808≤6810659209 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28716 808≤119253923250 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28716) (d:=808) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28716) (d:=808) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28716) (a:=5017) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5017+j=7409+j+808 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5017+512+j=7921+j+808 by omega])
  have bound : (centeredDebit 28716 rowFee:ℝ)≤531549270346 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6073 stageAt ceilingAt) 0 6553=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6073 stageAt ceilingAt), 6553

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6073
    stageAt ceilingAt 0 6553=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6073
    0 6553 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29128 29132 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=348) (j:=202) (start:=8217) (headCount:=6553) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29128 29132 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29128 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=348) (marks:=531549270346) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row348

namespace Row349

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row349-head.bin" 6557
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9076969, 812
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 812=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6557=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=812) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28720

private def rowFee : ℕ → ℕ := fees 28720 8221 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29132 29136 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209232653992 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209232653992 from fiveReceiptSum% 209232653992)

private theorem medium : middleWord rowFee=35974955625 := fiveReceiptSum% 35974955625

private theorem headCost : receiptPart 0 5021 headTerm=160334427033 := fiveMomentPart% 5021, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row349-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28720 rowFee≤531552686807 := by
  have middleCost : middleBudget words 512 28720 812≤6806495064 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28720 812≤119204155093 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28720) (d:=812) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28720) (d:=812) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28720) (a:=5021) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5021+j=7409+j+812 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5021+512+j=7921+j+812 by omega])
  have bound : (centeredDebit 28720 rowFee:ℝ)≤531552686807 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6069 stageAt ceilingAt) 0 6557=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6069 stageAt ceilingAt), 6557

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6069
    stageAt ceilingAt 0 6557=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6069
    0 6557 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29132 29136 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=349) (j:=203) (start:=8221) (headCount:=6557) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29132 29136 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29132 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=349) (marks:=531552686807) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row349

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
