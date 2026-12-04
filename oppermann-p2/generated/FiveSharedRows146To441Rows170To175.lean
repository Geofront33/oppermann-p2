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

namespace Row170

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row170-head.bin" 5841
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4298385, 96
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 96=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5841=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=96) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28004

private def rowFee : ℕ → ℕ := fees 28004 7505 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28416 28420 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208861312089 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208861312089 from fiveReceiptSum% 208861312089)

private theorem medium : middleWord rowFee=35900379303 := fiveReceiptSum% 35900379303

private theorem headCost : receiptPart 0 4305 headTerm=149838143505 := fiveMomentPart% 4305, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row170-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28004 rowFee≤530917526314 := by
  have middleCost : middleBudget words 512 28004 96≤7625046789 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28004 96≤128692644628 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28004) (d:=96) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28004) (d:=96) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28004) (a:=4305) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4305+j=7409+j+96 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4305+512+j=7921+j+96 by omega])
  have bound : (centeredDebit 28004 rowFee:ℝ)≤530917526314 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6785 stageAt ceilingAt) 0 5841=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6785 stageAt ceilingAt), 5841

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6785
    stageAt ceilingAt 0 5841=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6785
    0 5841 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28416 28420 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=170) (j:=24) (start:=7505) (headCount:=5841) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28416 28420 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28416 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=170) (marks:=530917526314) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row170

namespace Row171

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row171-head.bin" 5845
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4324725, 100
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 100=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5845=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=100) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28008

private def rowFee : ℕ → ℕ := fees 28008 7509 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28420 28424 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208863439346 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208863439346 from fiveReceiptSum% 208863439346)

private theorem medium : middleWord rowFee=35900806525 := fiveReceiptSum% 35900806525

private theorem headCost : receiptPart 0 4309 headTerm=149901016366 := fiveMomentPart% 4309, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row171-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28008 rowFee≤530921478955 := by
  have middleCost : middleBudget words 512 28008 100≤7620027116 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28008 100≤128636189602 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28008) (d:=100) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28008) (d:=100) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28008) (a:=4309) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4309+j=7409+j+100 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4309+512+j=7921+j+100 by omega])
  have bound : (centeredDebit 28008 rowFee:ℝ)≤530921478955 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6781 stageAt ceilingAt) 0 5845=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6781 stageAt ceilingAt), 5845

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6781
    stageAt ceilingAt 0 5845=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6781
    0 5845 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28420 28424 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=171) (j:=25) (start:=7509) (headCount:=5845) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28420 28424 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28420 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=171) (marks:=530921478955) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row171

namespace Row172

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row172-head.bin" 5849
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4351069, 104
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 104=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5849=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=104) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28012

private def rowFee : ℕ → ℕ := fees 28012 7513 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28424 28428 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208865566007 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208865566007 from fiveReceiptSum% 208865566007)

private theorem medium : middleWord rowFee=35901233617 := fiveReceiptSum% 35901233617

private theorem headCost : receiptPart 0 4313 headTerm=149963832661 := fiveMomentPart% 4313, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row172-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28012 rowFee≤530925420991 := by
  have middleCost : middleBudget words 512 28012 104≤7615012929 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28012 104≤128579775777 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28012) (d:=104) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28012) (d:=104) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28012) (a:=4313) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4313+j=7409+j+104 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4313+512+j=7921+j+104 by omega])
  have bound : (centeredDebit 28012 rowFee:ℝ)≤530925420991 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6777 stageAt ceilingAt) 0 5849=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6777 stageAt ceilingAt), 5849

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6777
    stageAt ceilingAt 0 5849=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6777
    0 5849 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28424 28428 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=172) (j:=26) (start:=7513) (headCount:=5849) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28424 28428 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28424 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=172) (marks:=530925420991) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row172

namespace Row173

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row173-head.bin" 5853
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4377417, 108
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 108=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5853=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=108) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28016

private def rowFee : ℕ → ℕ := fees 28016 7517 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28428 28432 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208867692060 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208867692060 from fiveReceiptSum% 208867692060)

private theorem medium : middleWord rowFee=35901660587 := fiveReceiptSum% 35901660587

private theorem headCost : receiptPart 0 4317 headTerm=150026592180 := fiveMomentPart% 4317, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row173-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28016 rowFee≤530929352151 := by
  have middleCost : middleBudget words 512 28016 108≤7610004218 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28016 108≤128523403106 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28016) (d:=108) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28016) (d:=108) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28016) (a:=4317) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4317+j=7409+j+108 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4317+512+j=7921+j+108 by omega])
  have bound : (centeredDebit 28016 rowFee:ℝ)≤530929352151 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6773 stageAt ceilingAt) 0 5853=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6773 stageAt ceilingAt), 5853

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6773
    stageAt ceilingAt 0 5853=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6773
    0 5853 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28428 28432 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=173) (j:=27) (start:=7517) (headCount:=5853) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28428 28432 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28428 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=173) (marks:=530929352151) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row173

namespace Row174

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row174-head.bin" 5857
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4403769, 112
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 112=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5857=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=112) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28020

private def rowFee : ℕ → ℕ := fees 28020 7521 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28432 28436 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208869817545 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208869817545 from fiveReceiptSum% 208869817545)

private theorem medium : middleWord rowFee=35902087447 := fiveReceiptSum% 35902087447

private theorem headCost : receiptPart 0 4321 headTerm=150089295307 := fiveMomentPart% 4321, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row174-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28020 rowFee≤530933272822 := by
  have middleCost : middleBudget words 512 28020 112≤7605000976 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28020 112≤128467071547 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28020) (d:=112) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28020) (d:=112) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28020) (a:=4321) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4321+j=7409+j+112 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4321+512+j=7921+j+112 by omega])
  have bound : (centeredDebit 28020 rowFee:ℝ)≤530933272822 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6769 stageAt ceilingAt) 0 5857=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6769 stageAt ceilingAt), 5857

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6769
    stageAt ceilingAt 0 5857=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6769
    0 5857 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28432 28436 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=174) (j:=28) (start:=7521) (headCount:=5857) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28432 28436 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28432 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=174) (marks:=530933272822) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row174

namespace Row175

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row175-head.bin" 5861
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4430125, 116
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 116=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5861=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=116) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28024

private def rowFee : ℕ → ℕ := fees 28024 7525 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28436 28440 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208871942377 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208871942377 from fiveReceiptSum% 208871942377)

private theorem medium : middleWord rowFee=35902514178 := fiveReceiptSum% 35902514178

private theorem headCost : receiptPart 0 4325 headTerm=150151941885 := fiveMomentPart% 4325, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row175-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28024 rowFee≤530937182687 := by
  have middleCost : middleBudget words 512 28024 116≤7600003194 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28024 116≤128410781053 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28024) (d:=116) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28024) (d:=116) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28024) (a:=4325) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4325+j=7409+j+116 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4325+512+j=7921+j+116 by omega])
  have bound : (centeredDebit 28024 rowFee:ℝ)≤530937182687 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6765 stageAt ceilingAt) 0 5861=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6765 stageAt ceilingAt), 5861

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6765
    stageAt ceilingAt 0 5861=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6765
    0 5861 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28436 28440 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=175) (j:=29) (start:=7525) (headCount:=5861) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28436 28440 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28436 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=175) (marks:=530937182687) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row175

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
