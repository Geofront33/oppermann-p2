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

namespace Row326

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row326-head.bin" 6465
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8455785, 720
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 720=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6465=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=720) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28628

private def rowFee : ℕ → ℕ := fees 28628 8129 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29040 29044 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209185979689 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209185979689 from fiveReceiptSum% 209185979689)

private theorem medium : middleWord rowFee=35965582052 := fiveReceiptSum% 35965582052

private theorem headCost : receiptPart 0 4929 headTerm=159061375653 := fiveMomentPart% 4929, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row326-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28628 rowFee≤531473825972 := by
  have middleCost : middleBudget words 512 28628 720≤6903344316 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28628 720≤120357544262 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28628) (d:=720) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28628) (d:=720) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28628) (a:=4929) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4929+j=7409+j+720 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4929+512+j=7921+j+720 by omega])
  have bound : (centeredDebit 28628 rowFee:ℝ)≤531473825972 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6161 stageAt ceilingAt) 0 6465=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6161 stageAt ceilingAt), 6465

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6161
    stageAt ceilingAt 0 6465=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6161
    0 6465 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29040 29044 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=326) (j:=180) (start:=8129) (headCount:=6465) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29040 29044 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29040 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=326) (marks:=531473825972) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row326

namespace Row327

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row327-head.bin" 6469
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8482749, 724
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 724=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6469=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=724) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28632

private def rowFee : ℕ → ℕ := fees 28632 8133 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29044 29048 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209188015246 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209188015246 from fiveReceiptSum% 209188015246)

private theorem medium : middleWord rowFee=35965990849 := fiveReceiptSum% 35965990849

private theorem headCost : receiptPart 0 4933 headTerm=159117161909 := fiveMomentPart% 4933, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row327-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28632 rowFee≤531477269317 := by
  have middleCost : middleBudget words 512 28632 724≤6899086310 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28632 724≤120307015003 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28632) (d:=724) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28632) (d:=724) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28632) (a:=4933) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4933+j=7409+j+724 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4933+512+j=7921+j+724 by omega])
  have bound : (centeredDebit 28632 rowFee:ℝ)≤531477269317 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6157 stageAt ceilingAt) 0 6469=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6157 stageAt ceilingAt), 6469

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6157
    stageAt ceilingAt 0 6469=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6157
    0 6469 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29044 29048 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=327) (j:=181) (start:=8133) (headCount:=6469) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29044 29048 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29044 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=327) (marks:=531477269317) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row327

namespace Row328

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row328-head.bin" 6473
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8509717, 728
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 728=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6473=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=728) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28636

private def rowFee : ℕ → ℕ := fees 28636 8137 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29048 29052 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209190050235 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209190050235 from fiveReceiptSum% 209190050235)

private theorem medium : middleWord rowFee=35966399537 := fiveReceiptSum% 35966399537

private theorem headCost : receiptPart 0 4937 headTerm=159172901597 := fiveMomentPart% 4937, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row328-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28636 rowFee≤531480704715 := by
  have middleCost : middleBudget words 512 28636 728≤6894832636 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28636 728≤120256520710 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28636) (d:=728) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28636) (d:=728) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28636) (a:=4937) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4937+j=7409+j+728 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4937+512+j=7921+j+728 by omega])
  have bound : (centeredDebit 28636 rowFee:ℝ)≤531480704715 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6153 stageAt ceilingAt) 0 6473=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6153 stageAt ceilingAt), 6473

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6153
    stageAt ceilingAt 0 6473=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6153
    0 6473 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29048 29052 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=328) (j:=182) (start:=8137) (headCount:=6473) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29048 29052 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29048 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=328) (marks:=531480704715) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row328

namespace Row329

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row329-head.bin" 6477
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8536689, 732
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 732=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6477=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=732) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28640

private def rowFee : ℕ → ℕ := fees 28640 8141 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29052 29056 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209192084646 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209192084646 from fiveReceiptSum% 209192084646)

private theorem medium : middleWord rowFee=35966808106 := fiveReceiptSum% 35966808106

private theorem headCost : receiptPart 0 4941 headTerm=159228604221 := fiveMomentPart% 4941, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row329-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28640 rowFee≤531484141609 := by
  have middleCost : middleBudget words 512 28640 732≤6890583288 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28640 732≤120206061348 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28640) (d:=732) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28640) (d:=732) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28640) (a:=4941) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4941+j=7409+j+732 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4941+512+j=7921+j+732 by omega])
  have bound : (centeredDebit 28640 rowFee:ℝ)≤531484141609 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6149 stageAt ceilingAt) 0 6477=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6149 stageAt ceilingAt), 6477

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6149
    stageAt ceilingAt 0 6477=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6149
    0 6477 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29052 29056 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=329) (j:=183) (start:=8141) (headCount:=6477) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29052 29056 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29052 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=329) (marks:=531484141609) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row329

namespace Row330

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row330-head.bin" 6481
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8563665, 736
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 736=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6481=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=736) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28644

private def rowFee : ℕ → ℕ := fees 28644 8145 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29056 29060 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209194118495 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209194118495 from fiveReceiptSum% 209194118495)

private theorem medium : middleWord rowFee=35967216566 := fiveReceiptSum% 35967216566

private theorem headCost : receiptPart 0 4945 headTerm=159284269873 := fiveMomentPart% 4945, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row330-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28644 rowFee≤531487580073 := by
  have middleCost : middleBudget words 512 28644 736≤6886338259 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28644 736≤120155636880 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28644) (d:=736) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28644) (d:=736) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28644) (a:=4945) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4945+j=7409+j+736 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4945+512+j=7921+j+736 by omega])
  have bound : (centeredDebit 28644 rowFee:ℝ)≤531487580073 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6145 stageAt ceilingAt) 0 6481=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6145 stageAt ceilingAt), 6481

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6145
    stageAt ceilingAt 0 6481=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6145
    0 6481 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29056 29060 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=330) (j:=184) (start:=8145) (headCount:=6481) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29056 29060 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29056 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=330) (marks:=531487580073) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row330

namespace Row331

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row331-head.bin" 6485
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 8590645, 740
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 740=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6485=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=740) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28648

private def rowFee : ℕ → ℕ := fees 28648 8149 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29060 29064 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209196151763 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209196151763 from fiveReceiptSum% 209196151763)

private theorem medium : middleWord rowFee=35967624904 := fiveReceiptSum% 35967624904

private theorem headCost : receiptPart 0 4949 headTerm=159339897807 := fiveMomentPart% 4949, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row331-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28648 rowFee≤531491019290 := by
  have middleCost : middleBudget words 512 28648 740≤6882097543 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28648 740≤120105247273 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28648) (d:=740) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28648) (d:=740) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28648) (a:=4949) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4949+j=7409+j+740 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4949+512+j=7921+j+740 by omega])
  have bound : (centeredDebit 28648 rowFee:ℝ)≤531491019290 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6141 stageAt ceilingAt) 0 6485=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6141 stageAt ceilingAt), 6485

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6141
    stageAt ceilingAt 0 6485=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6141
    0 6485 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29060 29064 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=331) (j:=185) (start:=8149) (headCount:=6485) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29060 29064 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29060 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=331) (marks:=531491019290) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row331

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
