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

namespace Row158

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row158-head.bin" 5793
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3982617, 48
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 48=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5793=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=48) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27956

private def rowFee : ℕ → ℕ := fees 27956 7457 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28368 28372 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208835737335 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208835737335 from fiveReceiptSum% 208835737335)

private theorem medium : middleWord rowFee=35895243149 := fiveReceiptSum% 35895243149

private theorem headCost : receiptPart 0 4257 headTerm=149079206192 := fiveMomentPart% 4257, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row158-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27956 rowFee≤530869235463 := by
  have middleCost : middleBudget words 512 27956 48≤7685713893 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27956 48≤129373334894 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27956) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27956) (d:=48) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27956) (a:=4257) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4257+j=7409+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4257+512+j=7921+j+48 by omega])
  have bound : (centeredDebit 27956 rowFee:ℝ)≤530869235463 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6833 stageAt ceilingAt) 0 5793=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6833 stageAt ceilingAt), 5793

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6833
    stageAt ceilingAt 0 5793=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6833
    0 5793 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28368 28372 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=158) (j:=12) (start:=7457) (headCount:=5793) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28368 28372 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28368 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=158) (marks:=530869235463) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row158

namespace Row159

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row159-head.bin" 5797
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4008909, 52
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 52=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5797=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=52) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27960

private def rowFee : ℕ → ℕ := fees 27960 7461 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28372 28376 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208837871900 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208837871900 from fiveReceiptSum% 208837871900)

private theorem medium : middleWord rowFee=35895671835 := fiveReceiptSum% 35895671835

private theorem headCost : receiptPart 0 4261 headTerm=149142767838 := fiveMomentPart% 4261, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row159-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27960 rowFee≤530873321248 := by
  have middleCost : middleBudget words 512 27960 52≤7680627716 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27960 52≤129316381959 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27960) (d:=52) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27960) (d:=52) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27960) (a:=4261) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4261+j=7409+j+52 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4261+512+j=7921+j+52 by omega])
  have bound : (centeredDebit 27960 rowFee:ℝ)≤530873321248 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6829 stageAt ceilingAt) 0 5797=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6829 stageAt ceilingAt), 5797

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6829
    stageAt ceilingAt 0 5797=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6829
    0 5797 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28372 28376 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=159) (j:=13) (start:=7461) (headCount:=5797) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28372 28376 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28372 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=159) (marks:=530873321248) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row159

namespace Row160

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row160-head.bin" 5801
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4035205, 56
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 56=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5801=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=56) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27964

private def rowFee : ℕ → ℕ := fees 27964 7465 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28376 28380 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208840005856 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208840005856 from fiveReceiptSum% 208840005856)

private theorem medium : middleWord rowFee=35896100397 := fiveReceiptSum% 35896100397

private theorem headCost : receiptPart 0 4265 headTerm=149206271543 := fiveMomentPart% 4265, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row160-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27964 rowFee≤530877395689 := by
  have middleCost : middleBudget words 512 27964 56≤7675547128 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27964 56≤129259470765 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27964) (d:=56) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27964) (d:=56) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27964) (a:=4265) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4265+j=7409+j+56 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4265+512+j=7921+j+56 by omega])
  have bound : (centeredDebit 27964 rowFee:ℝ)≤530877395689 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6825 stageAt ceilingAt) 0 5801=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6825 stageAt ceilingAt), 5801

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6825
    stageAt ceilingAt 0 5801=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6825
    0 5801 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28376 28380 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=160) (j:=14) (start:=7465) (headCount:=5801) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28376 28380 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28376 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=160) (marks:=530877395689) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row160

namespace Row161

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row161-head.bin" 5805
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4061505, 60
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 60=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5805=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=60) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27968

private def rowFee : ℕ → ℕ := fees 27968 7469 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28380 28384 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208842139242 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208842139242 from fiveReceiptSum% 208842139242)

private theorem medium : middleWord rowFee=35896528841 := fiveReceiptSum% 35896528841

private theorem headCost : receiptPart 0 4269 headTerm=149269717362 := fiveMomentPart% 4269, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row161-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27968 rowFee≤530881458835 := by
  have middleCost : middleBudget words 512 27968 60≤7670472123 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27968 60≤129202601267 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27968) (d:=60) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27968) (d:=60) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27968) (a:=4269) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4269+j=7409+j+60 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4269+512+j=7921+j+60 by omega])
  have bound : (centeredDebit 27968 rowFee:ℝ)≤530881458835 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6821 stageAt ceilingAt) 0 5805=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6821 stageAt ceilingAt), 5805

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6821
    stageAt ceilingAt 0 5805=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6821
    0 5805 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28380 28384 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=161) (j:=15) (start:=7469) (headCount:=5805) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28380 28384 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28380 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=161) (marks:=530881458835) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row161

namespace Row162

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row162-head.bin" 5809
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4087809, 64
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 64=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5809=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=64) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27972

private def rowFee : ℕ → ℕ := fees 27972 7473 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28384 28388 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208844272003 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208844272003 from fiveReceiptSum% 208844272003)

private theorem medium : middleWord rowFee=35896957156 := fiveReceiptSum% 35896957156

private theorem headCost : receiptPart 0 4273 headTerm=149333105474 := fiveMomentPart% 4273, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row162-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27972 rowFee≤530885510742 := by
  have middleCost : middleBudget words 512 27972 64≤7665402690 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27972 64≤129145773419 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27972) (d:=64) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27972) (d:=64) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27972) (a:=4273) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4273+j=7409+j+64 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4273+512+j=7921+j+64 by omega])
  have bound : (centeredDebit 27972 rowFee:ℝ)≤530885510742 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6817 stageAt ceilingAt) 0 5809=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6817 stageAt ceilingAt), 5809

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6817
    stageAt ceilingAt 0 5809=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6817
    0 5809 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28384 28388 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=162) (j:=16) (start:=7473) (headCount:=5809) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28384 28388 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28384 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=162) (marks:=530885510742) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row162

namespace Row163

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row163-head.bin" 5813
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4114117, 68
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 68=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5813=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=68) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27976

private def rowFee : ℕ → ℕ := fees 27976 7477 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28388 28392 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208846404139 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208846404139 from fiveReceiptSum% 208846404139)

private theorem medium : middleWord rowFee=35897385353 := fiveReceiptSum% 35897385353

private theorem headCost : receiptPart 0 4277 headTerm=149396435844 := fiveMomentPart% 4277, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row163-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27976 rowFee≤530889551333 := by
  have middleCost : middleBudget words 512 27976 68≤7660338820 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27976 68≤129088987177 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27976) (d:=68) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27976) (d:=68) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27976) (a:=4277) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4277+j=7409+j+68 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4277+512+j=7921+j+68 by omega])
  have bound : (centeredDebit 27976 rowFee:ℝ)≤530889551333 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6813 stageAt ceilingAt) 0 5813=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6813 stageAt ceilingAt), 5813

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6813
    stageAt ceilingAt 0 5813=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6813
    0 5813 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28388 28392 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=163) (j:=17) (start:=7477) (headCount:=5813) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28388 28392 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28388 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=163) (marks:=530889551333) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row163

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
