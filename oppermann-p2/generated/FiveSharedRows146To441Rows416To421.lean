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

namespace Row416

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row416-head.bin" 6825
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10898565, 1080
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1080=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6825=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1080) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28988

private def rowFee : ℕ → ℕ := fees 28988 8489 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29400 29404 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209366929732 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209366929732 from fiveReceiptSum% 209366929732)

private theorem medium : middleWord rowFee=36001922160 := fiveReceiptSum% 36001922160

private theorem headCost : receiptPart 0 5289 headTerm=163927861007 := fiveMomentPart% 5289, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row416-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28988 rowFee≤531779362259 := by
  have middleCost : middleBudget words 512 28988 1080≤6536761084 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28988 1080≤115945888276 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28988) (d:=1080) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28988) (d:=1080) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28988) (a:=5289) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5289+j=7409+j+1080 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5289+512+j=7921+j+1080 by omega])
  have bound : (centeredDebit 28988 rowFee:ℝ)≤531779362259 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5801 stageAt ceilingAt) 0 6825=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5801 stageAt ceilingAt), 6825

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5801
    stageAt ceilingAt 0 6825=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5801
    0 6825 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29400 29404 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=416) (j:=270) (start:=8489) (headCount:=6825) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29400 29404 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29400 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=416) (marks:=531779362259) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row416

namespace Row417

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row417-head.bin" 6829
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10925889, 1084
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1084=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6829=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1084) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28992

private def rowFee : ℕ → ℕ := fees 28992 8493 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29404 29408 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209368915048 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209368915048 from fiveReceiptSum% 209368915048)

private theorem medium : middleWord rowFee=36002320867 := fiveReceiptSum% 36002320867

private theorem headCost : receiptPart 0 5293 headTerm=163980236479 := fiveMomentPart% 5293, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row417-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28992 rowFee≤531782710324 := by
  have middleCost : middleBudget words 512 28992 1084≤6532869020 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28992 1084≤115898368910 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28992) (d:=1084) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28992) (d:=1084) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28992) (a:=5293) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5293+j=7409+j+1084 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5293+512+j=7921+j+1084 by omega])
  have bound : (centeredDebit 28992 rowFee:ℝ)≤531782710324 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5797 stageAt ceilingAt) 0 6829=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5797 stageAt ceilingAt), 6829

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5797
    stageAt ceilingAt 0 6829=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5797
    0 6829 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29404 29408 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=417) (j:=271) (start:=8493) (headCount:=6829) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29404 29408 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29404 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=417) (marks:=531782710324) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row417

namespace Row418

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row418-head.bin" 6833
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10953217, 1088
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1088=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6833=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1088) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28996

private def rowFee : ℕ → ℕ := fees 28996 8497 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29408 29412 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209370899800 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209370899800 from fiveReceiptSum% 209370899800)

private theorem medium : middleWord rowFee=36002719465 := fiveReceiptSum% 36002719465

private theorem headCost : receiptPart 0 5297 headTerm=164032578392 := fiveMomentPart% 5297, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row418-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28996 rowFee≤531786059917 := by
  have middleCost : middleBudget words 512 28996 1088≤6528980767 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28996 1088≤115850881493 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28996) (d:=1088) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28996) (d:=1088) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28996) (a:=5297) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5297+j=7409+j+1088 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5297+512+j=7921+j+1088 by omega])
  have bound : (centeredDebit 28996 rowFee:ℝ)≤531786059917 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5793 stageAt ceilingAt) 0 6833=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5793 stageAt ceilingAt), 6833

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5793
    stageAt ceilingAt 0 6833=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5793
    0 6833 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29408 29412 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=418) (j:=272) (start:=8497) (headCount:=6833) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29408 29412 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29408 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=418) (marks:=531786059917) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row418

namespace Row419

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row419-head.bin" 6837
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10980549, 1092
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1092=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6837=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1092) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29000

private def rowFee : ℕ → ℕ := fees 29000 8501 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29412 29416 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209372884026 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209372884026 from fiveReceiptSum% 209372884026)

private theorem medium : middleWord rowFee=36003117959 := fiveReceiptSum% 36003117959

private theorem headCost : receiptPart 0 5301 headTerm=164084885997 := fiveMomentPart% 5301, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row419-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29000 rowFee≤531789410293 := by
  have middleCost : middleBudget words 512 29000 1092≤6525096317 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29000 1092≤115803425994 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29000) (d:=1092) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29000) (d:=1092) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29000) (a:=5301) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5301+j=7409+j+1092 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5301+512+j=7921+j+1092 by omega])
  have bound : (centeredDebit 29000 rowFee:ℝ)≤531789410293 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5789 stageAt ceilingAt) 0 6837=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5789 stageAt ceilingAt), 6837

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5789
    stageAt ceilingAt 0 6837=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5789
    0 6837 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29412 29416 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=419) (j:=273) (start:=8501) (headCount:=6837) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29412 29416 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29412 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=419) (marks:=531789410293) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row419

namespace Row420

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row420-head.bin" 6841
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11007885, 1096
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1096=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6841=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1096) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29004

private def rowFee : ℕ → ℕ := fees 29004 8505 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29416 29420 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209374867691 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209374867691 from fiveReceiptSum% 209374867691)

private theorem medium : middleWord rowFee=36003516338 := fiveReceiptSum% 36003516338

private theorem headCost : receiptPart 0 5305 headTerm=164137150880 := fiveMomentPart% 5305, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row420-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29004 rowFee≤531792752955 := by
  have middleCost : middleBudget words 512 29004 1096≤6521215665 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29004 1096≤115756002381 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29004) (d:=1096) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29004) (d:=1096) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29004) (a:=5305) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5305+j=7409+j+1096 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5305+512+j=7921+j+1096 by omega])
  have bound : (centeredDebit 29004 rowFee:ℝ)≤531792752955 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5785 stageAt ceilingAt) 0 6841=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5785 stageAt ceilingAt), 6841

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5785
    stageAt ceilingAt 0 6841=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5785
    0 6841 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29416 29420 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=420) (j:=274) (start:=8505) (headCount:=6841) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29416 29420 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29416 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=420) (marks:=531792752955) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row420

namespace Row421

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row421-head.bin" 6845
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11035225, 1100
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1100=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6845=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1100) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29008

private def rowFee : ℕ → ℕ := fees 29008 8509 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29420 29424 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209376850837 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209376850837 from fiveReceiptSum% 209376850837)

private theorem medium : middleWord rowFee=36003914608 := fiveReceiptSum% 36003914608

private theorem headCost : receiptPart 0 5309 headTerm=164189382217 := fiveMomentPart% 5309, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row421-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29008 rowFee≤531796097091 := by
  have middleCost : middleBudget words 512 29008 1100≤6517338807 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29008 1100≤115708610622 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29008) (d:=1100) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29008) (d:=1100) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29008) (a:=5309) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5309+j=7409+j+1100 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5309+512+j=7921+j+1100 by omega])
  have bound : (centeredDebit 29008 rowFee:ℝ)≤531796097091 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5781 stageAt ceilingAt) 0 6845=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5781 stageAt ceilingAt), 6845

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5781
    stageAt ceilingAt 0 6845=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5781
    0 6845 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29420 29424 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=421) (j:=275) (start:=8509) (headCount:=6845) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29420 29424 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29420 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=421) (marks:=531796097091) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row421

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
