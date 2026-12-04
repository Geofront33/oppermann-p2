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

namespace Row152

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row152-head.bin" 5769
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3824949, 24
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 24=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5769=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=24) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27932

private def rowFee : ℕ → ℕ := fees 27932 7433 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28344 28348 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208822916966 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208822916966 from fiveReceiptSum% 208822916966)

private theorem medium : middleWord rowFee=35892668446 := fiveReceiptSum% 35892668446

private theorem headCost : receiptPart 0 4233 headTerm=148696613353 := fiveMomentPart% 4233, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row152-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27932 rowFee≤530844479250 := by
  have middleCost : middleBudget words 512 27932 24≤7716348852 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27932 24≤129715931633 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27932) (d:=24) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27932) (d:=24) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27932) (a:=4233) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4233+j=7409+j+24 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4233+512+j=7921+j+24 by omega])
  have bound : (centeredDebit 27932 rowFee:ℝ)≤530844479250 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6857 stageAt ceilingAt) 0 5769=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6857 stageAt ceilingAt), 5769

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6857
    stageAt ceilingAt 0 5769=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6857
    0 5769 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28344 28348 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=152) (j:=6) (start:=7433) (headCount:=5769) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28344 28348 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28344 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=152) (marks:=530844479250) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row152

namespace Row153

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row153-head.bin" 5773
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3851217, 28
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 28=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5773=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=28) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27936

private def rowFee : ℕ → ℕ := fees 27936 7437 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28348 28352 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208825055252 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208825055252 from fiveReceiptSum% 208825055252)

private theorem medium : middleWord rowFee=35893097876 := fiveReceiptSum% 35893097876

private theorem headCost : receiptPart 0 4237 headTerm=148760524886 := fiveMomentPart% 4237, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row153-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27936 rowFee≤530848634250 := by
  have middleCost : middleBudget words 512 27936 28≤7711228946 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27936 28≤129658727290 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27936) (d:=28) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27936) (d:=28) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27936) (a:=4237) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4237+j=7409+j+28 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4237+512+j=7921+j+28 by omega])
  have bound : (centeredDebit 27936 rowFee:ℝ)≤530848634250 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6853 stageAt ceilingAt) 0 5773=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6853 stageAt ceilingAt), 5773

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6853
    stageAt ceilingAt 0 5773=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6853
    0 5773 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28348 28352 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=153) (j:=7) (start:=7437) (headCount:=5773) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28348 28352 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28348 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=153) (marks:=530848634250) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row153

namespace Row154

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row154-head.bin" 5777
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3877489, 32
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 32=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5777=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=32) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27940

private def rowFee : ℕ → ℕ := fees 27940 7441 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28352 28356 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208827192862 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208827192862 from fiveReceiptSum% 208827192862)

private theorem medium : middleWord rowFee=35893527180 := fiveReceiptSum% 35893527180

private theorem headCost : receiptPart 0 4241 headTerm=148824377888 := fiveMomentPart% 4241, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row154-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27940 rowFee≤530852777577 := by
  have middleCost : middleBudget words 512 27940 32≤7706114684 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27940 32≤129601564963 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27940) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27940) (d:=32) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27940) (a:=4241) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4241+j=7409+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4241+512+j=7921+j+32 by omega])
  have bound : (centeredDebit 27940 rowFee:ℝ)≤530852777577 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6849 stageAt ceilingAt) 0 5777=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6849 stageAt ceilingAt), 5777

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6849
    stageAt ceilingAt 0 5777=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6849
    0 5777 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28352 28356 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=154) (j:=8) (start:=7441) (headCount:=5777) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28352 28356 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28352 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=154) (marks:=530852777577) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row154

namespace Row155

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row155-head.bin" 5781
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3903765, 36
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 36=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5781=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=36) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27944

private def rowFee : ℕ → ℕ := fees 27944 7445 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28356 28360 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208829329904 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208829329904 from fiveReceiptSum% 208829329904)

private theorem medium : middleWord rowFee=35893956351 := fiveReceiptSum% 35893956351

private theorem headCost : receiptPart 0 4245 headTerm=148888172402 := fiveMomentPart% 4245, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row155-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27944 rowFee≤530856909319 := by
  have middleCost : middleBudget words 512 27944 36≤7701006057 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27944 36≤129544444605 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27944) (d:=36) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27944) (d:=36) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27944) (a:=4245) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4245+j=7409+j+36 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4245+512+j=7921+j+36 by omega])
  have bound : (centeredDebit 27944 rowFee:ℝ)≤530856909319 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6845 stageAt ceilingAt) 0 5781=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6845 stageAt ceilingAt), 5781

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6845
    stageAt ceilingAt 0 5781=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6845
    0 5781 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28356 28360 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=155) (j:=9) (start:=7445) (headCount:=5781) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28356 28360 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28356 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=155) (marks:=530856909319) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row155

namespace Row156

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row156-head.bin" 5785
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3930045, 40
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 40=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5785=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=40) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27948

private def rowFee : ℕ → ℕ := fees 27948 7449 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28360 28364 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208831466308 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208831466308 from fiveReceiptSum% 208831466308)

private theorem medium : middleWord rowFee=35894385406 := fiveReceiptSum% 35894385406

private theorem headCost : receiptPart 0 4249 headTerm=148951908579 := fiveMomentPart% 4249, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row156-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27948 rowFee≤530861029520 := by
  have middleCost : middleBudget words 512 27948 40≤7695903055 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27948 40≤129487366172 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27948) (d:=40) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27948) (d:=40) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27948) (a:=4249) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4249+j=7409+j+40 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4249+512+j=7921+j+40 by omega])
  have bound : (centeredDebit 27948 rowFee:ℝ)≤530861029520 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6841 stageAt ceilingAt) 0 5785=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6841 stageAt ceilingAt), 5785

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6841
    stageAt ceilingAt 0 5785=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6841
    0 5785 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28360 28364 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=156) (j:=10) (start:=7449) (headCount:=5785) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28360 28364 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28360 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=156) (marks:=530861029520) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row156

namespace Row157

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row157-head.bin" 5789
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3956329, 44
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 44=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5789=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=44) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27952

private def rowFee : ℕ → ℕ := fees 27952 7453 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28364 28368 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208833602121 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208833602121 from fiveReceiptSum% 208833602121)

private theorem medium : middleWord rowFee=35894814341 := fiveReceiptSum% 35894814341

private theorem headCost : receiptPart 0 4253 headTerm=149015586424 := fiveMomentPart% 4253, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row157-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27952 rowFee≤530865138173 := by
  have middleCost : middleBudget words 512 27952 44≤7690805670 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27952 44≤129430329617 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27952) (d:=44) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27952) (d:=44) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27952) (a:=4253) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4253+j=7409+j+44 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4253+512+j=7921+j+44 by omega])
  have bound : (centeredDebit 27952 rowFee:ℝ)≤530865138173 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6837 stageAt ceilingAt) 0 5789=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6837 stageAt ceilingAt), 5789

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6837
    stageAt ceilingAt 0 5789=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6837
    0 5789 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28364 28368 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=157) (j:=11) (start:=7453) (headCount:=5789) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28364 28368 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28364 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=157) (marks:=530865138173) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row157

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
