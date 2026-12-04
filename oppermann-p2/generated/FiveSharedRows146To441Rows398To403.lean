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

namespace Row398

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row398-head.bin" 6753
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10407417, 1008
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1008=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6753=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1008) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28916

private def rowFee : ℕ → ℕ := fees 28916 8417 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29328 29332 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209331100134 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209331100134 from fiveReceiptSum% 209331100134)

private theorem medium : middleWord rowFee=35994726524 := fiveReceiptSum% 35994726524

private theorem headCost : receiptPart 0 5217 headTerm=162978868952 := fiveMomentPart% 5217, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row398-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28916 rowFee≤531718907631 := by
  have middleCost : middleBudget words 512 28916 1008≤6607475727 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28916 1008≤116806736294 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28916) (d:=1008) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28916) (d:=1008) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28916) (a:=5217) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5217+j=7409+j+1008 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5217+512+j=7921+j+1008 by omega])
  have bound : (centeredDebit 28916 rowFee:ℝ)≤531718907631 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5873 stageAt ceilingAt) 0 6753=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5873 stageAt ceilingAt), 6753

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5873
    stageAt ceilingAt 0 6753=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5873
    0 6753 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29328 29332 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=398) (j:=252) (start:=8417) (headCount:=6753) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29328 29332 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29328 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=398) (marks:=531718907631) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row398

namespace Row399

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row399-head.bin" 6757
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10434669, 1012
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1012=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6757=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1012) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28920

private def rowFee : ℕ → ℕ := fees 28920 8421 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29332 29336 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209333095392 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209333095392 from fiveReceiptSum% 209333095392)

private theorem medium : middleWord rowFee=35995127222 := fiveReceiptSum% 35995127222

private theorem headCost : receiptPart 0 5221 headTerm=163031904683 := fiveMomentPart% 5221, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row399-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28920 rowFee≤531722277886 := by
  have middleCost : middleBudget words 512 28920 1012≤6603514176 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28920 1012≤116758636413 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28920) (d:=1012) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28920) (d:=1012) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28920) (a:=5221) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5221+j=7409+j+1012 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5221+512+j=7921+j+1012 by omega])
  have bound : (centeredDebit 28920 rowFee:ℝ)≤531722277886 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5869 stageAt ceilingAt) 0 6757=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5869 stageAt ceilingAt), 6757

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5869
    stageAt ceilingAt 0 6757=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5869
    0 6757 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29332 29336 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=399) (j:=253) (start:=8421) (headCount:=6757) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29332 29336 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29332 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=399) (marks:=531722277886) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row399

namespace Row400

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row400-head.bin" 6761
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10461925, 1016
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1016=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6761=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1016) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28924

private def rowFee : ℕ → ℕ := fees 28924 8425 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29336 29340 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209335090042 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209335090042 from fiveReceiptSum% 209335090042)

private theorem medium : middleWord rowFee=35995527810 := fiveReceiptSum% 35995527810

private theorem headCost : receiptPart 0 5225 headTerm=163084897024 := fiveMomentPart% 5225, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row400-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28924 rowFee≤531725640462 := by
  have middleCost : middleBudget words 512 28924 1016≤6599556531 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28924 1016≤116710569055 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28924) (d:=1016) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28924) (d:=1016) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28924) (a:=5225) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5225+j=7409+j+1016 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5225+512+j=7921+j+1016 by omega])
  have bound : (centeredDebit 28924 rowFee:ℝ)≤531725640462 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5865 stageAt ceilingAt) 0 6761=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5865 stageAt ceilingAt), 6761

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5865
    stageAt ceilingAt 0 6761=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5865
    0 6761 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29336 29340 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=400) (j:=254) (start:=8425) (headCount:=6761) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29336 29340 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29336 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=400) (marks:=531725640462) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row400

namespace Row401

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row401-head.bin" 6765
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10489185, 1020
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1020=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6765=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1020) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28928

private def rowFee : ℕ → ℕ := fees 28928 8429 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29340 29344 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209337084135 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209337084135 from fiveReceiptSum% 209337084135)

private theorem medium : middleWord rowFee=35995928288 := fiveReceiptSum% 35995928288

private theorem headCost : receiptPart 0 5229 headTerm=163137855098 := fiveMomentPart% 5229, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row401-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28928 rowFee≤531729004497 := by
  have middleCost : middleBudget words 512 28928 1020≤6595602788 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28928 1020≤116662534188 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28928) (d:=1020) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28928) (d:=1020) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28928) (a:=5229) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5229+j=7409+j+1020 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5229+512+j=7921+j+1020 by omega])
  have bound : (centeredDebit 28928 rowFee:ℝ)≤531729004497 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5861 stageAt ceilingAt) 0 6765=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5861 stageAt ceilingAt), 6765

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5861
    stageAt ceilingAt 0 6765=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5861
    0 6765 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29340 29344 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=401) (j:=255) (start:=8429) (headCount:=6765) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29340 29344 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29340 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=401) (marks:=531729004497) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row401

namespace Row402

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row402-head.bin" 6769
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10516449, 1024
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1024=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6769=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1024) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28932

private def rowFee : ℕ → ℕ := fees 28932 8433 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29344 29348 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209339077717 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209339077717 from fiveReceiptSum% 209339077717)

private theorem medium : middleWord rowFee=35996328653 := fiveReceiptSum% 35996328653

private theorem headCost : receiptPart 0 5233 headTerm=163190778937 := fiveMomentPart% 5233, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row402-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28932 rowFee≤531732370028 := by
  have middleCost : middleBudget words 512 28932 1024≤6591652941 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28932 1024≤116614531780 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28932) (d:=1024) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28932) (d:=1024) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28932) (a:=5233) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5233+j=7409+j+1024 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5233+512+j=7921+j+1024 by omega])
  have bound : (centeredDebit 28932 rowFee:ℝ)≤531732370028 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5857 stageAt ceilingAt) 0 6769=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5857 stageAt ceilingAt), 6769

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5857
    stageAt ceilingAt 0 6769=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5857
    0 6769 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29344 29348 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=402) (j:=256) (start:=8433) (headCount:=6769) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29344 29348 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29344 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=402) (marks:=531732370028) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row402

namespace Row403

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row403-head.bin" 6773
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10543717, 1028
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1028=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6773=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1028) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28936

private def rowFee : ℕ → ℕ := fees 28936 8437 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29348 29352 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209341070716 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209341070716 from fiveReceiptSum% 209341070716)

private theorem medium : middleWord rowFee=35996728905 := fiveReceiptSum% 35996728905

private theorem headCost : receiptPart 0 5237 headTerm=163243667879 := fiveMomentPart% 5237, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row403-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28936 rowFee≤531735736282 := by
  have middleCost : middleBudget words 512 28936 1028≤6587706984 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28936 1028≤116566561798 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28936) (d:=1028) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28936) (d:=1028) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28936) (a:=5237) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5237+j=7409+j+1028 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5237+512+j=7921+j+1028 by omega])
  have bound : (centeredDebit 28936 rowFee:ℝ)≤531735736282 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5853 stageAt ceilingAt) 0 6773=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5853 stageAt ceilingAt), 6773

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5853
    stageAt ceilingAt 0 6773=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5853
    0 6773 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29348 29352 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=403) (j:=257) (start:=8437) (headCount:=6773) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29348 29352 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29348 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=403) (marks:=531735736282) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row403

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
