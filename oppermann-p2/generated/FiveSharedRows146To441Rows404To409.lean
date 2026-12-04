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

namespace Row404

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row404-head.bin" 6777
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10570989, 1032
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1032=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6777=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1032) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28940

private def rowFee : ℕ → ℕ := fees 28940 8441 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29352 29356 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209343063181 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209343063181 from fiveReceiptSum% 209343063181)

private theorem medium : middleWord rowFee=35997129050 := fiveReceiptSum% 35997129050

private theorem headCost : receiptPart 0 5241 headTerm=163296513508 := fiveMomentPart% 5241, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row404-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28940 rowFee≤531739094861 := by
  have middleCost : middleBudget words 512 28940 1032≤6583764912 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28940 1032≤116518624210 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28940) (d:=1032) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28940) (d:=1032) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28940) (a:=5241) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5241+j=7409+j+1032 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5241+512+j=7921+j+1032 by omega])
  have bound : (centeredDebit 28940 rowFee:ℝ)≤531739094861 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5849 stageAt ceilingAt) 0 6777=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5849 stageAt ceilingAt), 6777

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5849
    stageAt ceilingAt 0 6777=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5849
    0 6777 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29352 29356 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=404) (j:=258) (start:=8441) (headCount:=6777) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29352 29356 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29352 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=404) (marks:=531739094861) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row404

namespace Row405

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row405-head.bin" 6781
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10598265, 1036
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1036=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6781=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1036) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28944

private def rowFee : ℕ → ℕ := fees 28944 8445 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29356 29360 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209345055059 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209345055059 from fiveReceiptSum% 209345055059)

private theorem medium : middleWord rowFee=35997529081 := fiveReceiptSum% 35997529081

private theorem headCost : receiptPart 0 5245 headTerm=163349324971 := fiveMomentPart% 5245, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row405-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28944 rowFee≤531742454815 := by
  have middleCost : middleBudget words 512 28944 1036≤6579826719 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28944 1036≤116470718985 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28944) (d:=1036) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28944) (d:=1036) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28944) (a:=5245) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5245+j=7409+j+1036 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5245+512+j=7921+j+1036 by omega])
  have bound : (centeredDebit 28944 rowFee:ℝ)≤531742454815 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5845 stageAt ceilingAt) 0 6781=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5845 stageAt ceilingAt), 6781

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5845
    stageAt ceilingAt 0 6781=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5845
    0 6781 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29356 29360 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=405) (j:=259) (start:=8445) (headCount:=6781) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29356 29360 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29356 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=405) (marks:=531742454815) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row405

namespace Row406

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row406-head.bin" 6785
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10625545, 1040
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1040=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6785=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1040) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28948

private def rowFee : ℕ → ℕ := fees 28948 8449 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29360 29364 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209347046422 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209347046422 from fiveReceiptSum% 209347046422)

private theorem medium : middleWord rowFee=35997929001 := fiveReceiptSum% 35997929001

private theorem headCost : receiptPart 0 5249 headTerm=163402102449 := fiveMomentPart% 5249, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row406-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28948 rowFee≤531745816361 := by
  have middleCost : middleBudget words 512 28948 1040≤6575892400 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28948 1040≤116422846089 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28948) (d:=1040) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28948) (d:=1040) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28948) (a:=5249) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5249+j=7409+j+1040 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5249+512+j=7921+j+1040 by omega])
  have bound : (centeredDebit 28948 rowFee:ℝ)≤531745816361 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5841 stageAt ceilingAt) 0 6785=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5841 stageAt ceilingAt), 6785

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5841
    stageAt ceilingAt 0 6785=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5841
    0 6785 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29360 29364 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=406) (j:=260) (start:=8449) (headCount:=6785) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29360 29364 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29360 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=406) (marks:=531745816361) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row406

namespace Row407

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row407-head.bin" 6789
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10652829, 1044
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1044=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6789=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1044) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28952

private def rowFee : ℕ → ℕ := fees 28952 8453 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29364 29368 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209349037233 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209349037233 from fiveReceiptSum% 209349037233)

private theorem medium : middleWord rowFee=35998328823 := fiveReceiptSum% 35998328823

private theorem headCost : receiptPart 0 5253 headTerm=163454845137 := fiveMomentPart% 5253, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row407-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28952 rowFee≤531749178635 := by
  have middleCost : middleBudget words 512 28952 1044≤6571961950 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28952 1044≤116375005492 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28952) (d:=1044) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28952) (d:=1044) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28952) (a:=5253) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5253+j=7409+j+1044 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5253+512+j=7921+j+1044 by omega])
  have bound : (centeredDebit 28952 rowFee:ℝ)≤531749178635 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5837 stageAt ceilingAt) 0 6789=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5837 stageAt ceilingAt), 6789

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5837
    stageAt ceilingAt 0 6789=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5837
    0 6789 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29364 29368 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=407) (j:=261) (start:=8453) (headCount:=6789) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29364 29368 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29364 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=407) (marks:=531749178635) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row407

namespace Row408

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row408-head.bin" 6793
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10680117, 1048
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1048=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6793=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1048) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28956

private def rowFee : ℕ → ℕ := fees 28956 8457 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29368 29372 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209351027480 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209351027480 from fiveReceiptSum% 209351027480)

private theorem medium : middleWord rowFee=35998728519 := fiveReceiptSum% 35998728519

private theorem headCost : receiptPart 0 5257 headTerm=163507544690 := fiveMomentPart% 5257, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row408-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28956 rowFee≤531752533213 := by
  have middleCost : middleBudget words 512 28956 1048≤6568035363 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28956 1048≤116327197161 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28956) (d:=1048) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28956) (d:=1048) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28956) (a:=5257) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5257+j=7409+j+1048 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5257+512+j=7921+j+1048 by omega])
  have bound : (centeredDebit 28956 rowFee:ℝ)≤531752533213 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5833 stageAt ceilingAt) 0 6793=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5833 stageAt ceilingAt), 6793

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5833
    stageAt ceilingAt 0 6793=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5833
    0 6793 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29368 29372 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=408) (j:=262) (start:=8457) (headCount:=6793) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29368 29372 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29368 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=408) (marks:=531752533213) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row408

namespace Row409

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row409-head.bin" 6797
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10707409, 1052
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1052=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6797=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1052) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28960

private def rowFee : ℕ → ℕ := fees 28960 8461 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29372 29376 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209353017176 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209353017176 from fiveReceiptSum% 209353017176)

private theorem medium : middleWord rowFee=35999128112 := fiveReceiptSum% 35999128112

private theorem headCost : receiptPart 0 5261 headTerm=163560210231 := fiveMomentPart% 5261, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row409-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28960 rowFee≤531755889216 := by
  have middleCost : middleBudget words 512 28960 1052≤6564112633 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28960 1052≤116279421064 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28960) (d:=1052) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28960) (d:=1052) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28960) (a:=5261) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5261+j=7409+j+1052 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5261+512+j=7921+j+1052 by omega])
  have bound : (centeredDebit 28960 rowFee:ℝ)≤531755889216 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5829 stageAt ceilingAt) 0 6797=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5829 stageAt ceilingAt), 6797

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5829
    stageAt ceilingAt 0 6797=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5829
    0 6797 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29372 29376 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=409) (j:=263) (start:=8461) (headCount:=6797) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29372 29376 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29372 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=409) (marks:=531755889216) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row409

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
