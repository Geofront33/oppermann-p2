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

namespace Row224

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row224-head.bin" 6057
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5726469, 312
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 312=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6057=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=312) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28220

private def rowFee : ℕ → ℕ := fees 28220 7721 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28632 28636 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208975321870 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208975321870 from fiveReceiptSum% 208975321870)

private theorem medium : middleWord rowFee=35923275785 := fiveReceiptSum% 35923275785

private theorem headCost : receiptPart 0 4521 headTerm=153155297004 := fiveMomentPart% 4521, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row224-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28220 rowFee≤531117463919 := by
  have middleCost : middleBudget words 512 28220 312≤7361626086 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28220 312≤125701943174 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28220) (d:=312) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28220) (d:=312) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28220) (a:=4521) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4521+j=7409+j+312 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4521+512+j=7921+j+312 by omega])
  have bound : (centeredDebit 28220 rowFee:ℝ)≤531117463919 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6569 stageAt ceilingAt) 0 6057=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6569 stageAt ceilingAt), 6057

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6569
    stageAt ceilingAt 0 6057=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6569
    0 6057 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28632 28636 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=224) (j:=78) (start:=7721) (headCount:=6057) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28632 28636 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28632 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=224) (marks:=531117463919) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row224

namespace Row225

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row225-head.bin" 6061
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5753025, 316
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 316=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6061=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=316) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28224

private def rowFee : ℕ → ℕ := fees 28224 7725 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28636 28640 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208977416706 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208977416706 from fiveReceiptSum% 208977416706)

private theorem medium : middleWord rowFee=35923696487 := fiveReceiptSum% 35923696487

private theorem headCost : receiptPart 0 4525 headTerm=153215355244 := fiveMomentPart% 4525, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row225-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28224 rowFee≤531121009812 := by
  have middleCost : middleBudget words 512 28224 316≤7356890733 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28224 316≤125647650642 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28224) (d:=316) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28224) (d:=316) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28224) (a:=4525) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4525+j=7409+j+316 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4525+512+j=7921+j+316 by omega])
  have bound : (centeredDebit 28224 rowFee:ℝ)≤531121009812 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6565 stageAt ceilingAt) 0 6061=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6565 stageAt ceilingAt), 6061

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6565
    stageAt ceilingAt 0 6061=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6565
    0 6061 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28636 28640 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=225) (j:=79) (start:=7725) (headCount:=6061) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28636 28640 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28636 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=225) (marks:=531121009812) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row225

namespace Row226

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row226-head.bin" 6065
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5779585, 320
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 320=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6065=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=320) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28228

private def rowFee : ℕ → ℕ := fees 28228 7729 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28640 28644 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208979510961 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208979510961 from fiveReceiptSum% 208979510961)

private theorem medium : middleWord rowFee=35924117072 := fiveReceiptSum% 35924117072

private theorem headCost : receiptPart 0 4529 headTerm=153275371935 := fiveMomentPart% 4529, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row226-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28228 rowFee≤531124557384 := by
  have middleCost : middleBudget words 512 28228 320≤7352160425 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28228 320≤125593396991 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28228) (d:=320) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28228) (d:=320) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28228) (a:=4529) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4529+j=7409+j+320 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4529+512+j=7921+j+320 by omega])
  have bound : (centeredDebit 28228 rowFee:ℝ)≤531124557384 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6561 stageAt ceilingAt) 0 6065=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6561 stageAt ceilingAt), 6065

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6561
    stageAt ceilingAt 0 6065=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6561
    0 6065 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28640 28644 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=226) (j:=80) (start:=7729) (headCount:=6065) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28640 28644 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28640 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=226) (marks:=531124557384) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row226

namespace Row227

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row227-head.bin" 6069
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5806149, 324
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 324=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6069=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=324) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28232

private def rowFee : ℕ → ℕ := fees 28232 7733 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28644 28648 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208981604586 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208981604586 from fiveReceiptSum% 208981604586)

private theorem medium : middleWord rowFee=35924537539 := fiveReceiptSum% 35924537539

private theorem headCost : receiptPart 0 4533 headTerm=153335346225 := fiveMomentPart% 4533, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row227-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28232 rowFee≤531128105684 := by
  have middleCost : middleBudget words 512 28232 324≤7347435155 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28232 324≤125539182179 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28232) (d:=324) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28232) (d:=324) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28232) (a:=4533) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4533+j=7409+j+324 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4533+512+j=7921+j+324 by omega])
  have bound : (centeredDebit 28232 rowFee:ℝ)≤531128105684 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6557 stageAt ceilingAt) 0 6069=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6557 stageAt ceilingAt), 6069

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6557
    stageAt ceilingAt 0 6069=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6557
    0 6069 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28644 28648 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=227) (j:=81) (start:=7733) (headCount:=6069) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28644 28648 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28644 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=227) (marks:=531128105684) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row227

namespace Row228

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row228-head.bin" 6073
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5832717, 328
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 328=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6073=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=328) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28236

private def rowFee : ℕ → ℕ := fees 28236 7737 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28648 28652 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208983697667 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208983697667 from fiveReceiptSum% 208983697667)

private theorem medium : middleWord rowFee=35924957886 := fiveReceiptSum% 35924957886

private theorem headCost : receiptPart 0 4537 headTerm=153395269208 := fiveMomentPart% 4537, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row228-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28236 rowFee≤531131645839 := by
  have middleCost : middleBudget words 512 28236 328≤7342714913 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28236 328≤125485006165 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28236) (d:=328) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28236) (d:=328) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28236) (a:=4537) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4537+j=7409+j+328 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4537+512+j=7921+j+328 by omega])
  have bound : (centeredDebit 28236 rowFee:ℝ)≤531131645839 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6553 stageAt ceilingAt) 0 6073=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6553 stageAt ceilingAt), 6073

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6553
    stageAt ceilingAt 0 6073=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6553
    0 6073 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28648 28652 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=228) (j:=82) (start:=7737) (headCount:=6073) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28648 28652 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28648 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=228) (marks:=531131645839) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row228

namespace Row229

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row229-head.bin" 6077
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5859289, 332
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 332=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6077=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=332) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28240

private def rowFee : ℕ → ℕ := fees 28240 7741 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28652 28656 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208985790098 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208985790098 from fiveReceiptSum% 208985790098)

private theorem medium : middleWord rowFee=35925378114 := fiveReceiptSum% 35925378114

private theorem headCost : receiptPart 0 4541 headTerm=153455150610 := fiveMomentPart% 4541, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row229-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28240 rowFee≤531135187423 := by
  have middleCost : middleBudget words 512 28240 332≤7337999693 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28240 332≤125430868908 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28240) (d:=332) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28240) (d:=332) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28240) (a:=4541) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4541+j=7409+j+332 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4541+512+j=7921+j+332 by omega])
  have bound : (centeredDebit 28240 rowFee:ℝ)≤531135187423 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6549 stageAt ceilingAt) 0 6077=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6549 stageAt ceilingAt), 6077

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6549
    stageAt ceilingAt 0 6077=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6549
    0 6077 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28652 28656 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=229) (j:=83) (start:=7741) (headCount:=6077) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28652 28656 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28652 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=229) (marks:=531135187423) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row229

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
