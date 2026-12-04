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

namespace Row392

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row392-head.bin" 6729
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10243989, 984
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 984=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6729=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=984) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28892

private def rowFee : ℕ → ℕ := fees 28892 8393 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29304 29308 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209319117292 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209319117292 from fiveReceiptSum% 209319117292)

private theorem medium : middleWord rowFee=35992320011 := fiveReceiptSum% 35992320011

private theorem headCost : receiptPart 0 5193 headTerm=162659898757 := fiveMomentPart% 5193, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row392-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28892 rowFee≤531698683819 := by
  have middleCost : middleBudget words 512 28892 984≤6631327385 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28892 984≤117096020374 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28892) (d:=984) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28892) (d:=984) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28892) (a:=5193) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5193+j=7409+j+984 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5193+512+j=7921+j+984 by omega])
  have bound : (centeredDebit 28892 rowFee:ℝ)≤531698683819 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5897 stageAt ceilingAt) 0 6729=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5897 stageAt ceilingAt), 6729

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5897
    stageAt ceilingAt 0 6729=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5897
    0 6729 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29304 29308 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=392) (j:=246) (start:=8393) (headCount:=6729) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29304 29308 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29304 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=392) (marks:=531698683819) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row392

namespace Row393

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row393-head.bin" 6733
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10271217, 988
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 988=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6733=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=988) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28896

private def rowFee : ℕ → ℕ := fees 28896 8397 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29308 29312 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209321115828 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209321115828 from fiveReceiptSum% 209321115828)

private theorem medium : middleWord rowFee=35992721376 := fiveReceiptSum% 35992721376

private theorem headCost : receiptPart 0 5197 headTerm=162713151673 := fiveMomentPart% 5197, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row393-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28896 rowFee≤531702055829 := by
  have middleCost : middleBudget words 512 28896 988≤6627342277 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28896 988≤117047724675 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28896) (d:=988) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28896) (d:=988) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28896) (a:=5197) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5197+j=7409+j+988 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5197+512+j=7921+j+988 by omega])
  have bound : (centeredDebit 28896 rowFee:ℝ)≤531702055829 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5893 stageAt ceilingAt) 0 6733=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5893 stageAt ceilingAt), 6733

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5893
    stageAt ceilingAt 0 6733=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5893
    0 6733 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29308 29312 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=393) (j:=247) (start:=8397) (headCount:=6733) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29308 29312 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29308 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=393) (marks:=531702055829) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row393

namespace Row394

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row394-head.bin" 6737
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10298449, 992
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 992=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6737=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=992) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28900

private def rowFee : ℕ → ℕ := fees 28900 8401 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29312 29316 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209323113792 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209323113792 from fiveReceiptSum% 209323113792)

private theorem medium : middleWord rowFee=35993122623 := fiveReceiptSum% 35993122623

private theorem headCost : receiptPart 0 5201 headTerm=162766370112 := fiveMomentPart% 5201, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row394-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28900 rowFee≤531705429330 := by
  have middleCost : middleBudget words 512 28900 992≤6623361109 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28900 992≤116999461694 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28900) (d:=992) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28900) (d:=992) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28900) (a:=5201) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5201+j=7409+j+992 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5201+512+j=7921+j+992 by omega])
  have bound : (centeredDebit 28900 rowFee:ℝ)≤531705429330 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5889 stageAt ceilingAt) 0 6737=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5889 stageAt ceilingAt), 6737

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5889
    stageAt ceilingAt 0 6737=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5889
    0 6737 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29312 29316 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=394) (j:=248) (start:=8401) (headCount:=6737) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29312 29316 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29312 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=394) (marks:=531705429330) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row394

namespace Row395

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row395-head.bin" 6741
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10325685, 996
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 996=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6741=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=996) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28904

private def rowFee : ℕ → ℕ := fees 28904 8405 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29316 29320 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209325111202 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209325111202 from fiveReceiptSum% 209325111202)

private theorem medium : middleWord rowFee=35993523771 := fiveReceiptSum% 35993523771

private theorem headCost : receiptPart 0 5205 headTerm=162819553370 := fiveMomentPart% 5205, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row395-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28904 rowFee≤531708803616 := by
  have middleCost : middleBudget words 512 28904 996≤6619383876 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28904 996≤116951231397 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28904) (d:=996) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28904) (d:=996) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28904) (a:=5205) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5205+j=7409+j+996 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5205+512+j=7921+j+996 by omega])
  have bound : (centeredDebit 28904 rowFee:ℝ)≤531708803616 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5885 stageAt ceilingAt) 0 6741=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5885 stageAt ceilingAt), 6741

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5885
    stageAt ceilingAt 0 6741=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5885
    0 6741 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29316 29320 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=395) (j:=249) (start:=8405) (headCount:=6741) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29316 29320 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29316 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=395) (marks:=531708803616) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row395

namespace Row396

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row396-head.bin" 6745
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10352925, 1000
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1000=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6745=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1000) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28908

private def rowFee : ℕ → ℕ := fees 28908 8409 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29320 29324 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209327108090 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209327108090 from fiveReceiptSum% 209327108090)

private theorem medium : middleWord rowFee=35993924800 := fiveReceiptSum% 35993924800

private theorem headCost : receiptPart 0 5209 headTerm=162872692981 := fiveMomentPart% 5209, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row396-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28908 rowFee≤531712170196 := by
  have middleCost : middleBudget words 512 28908 1000≤6615410571 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28908 1000≤116903033754 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28908) (d:=1000) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28908) (d:=1000) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28908) (a:=5209) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5209+j=7409+j+1000 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5209+512+j=7921+j+1000 by omega])
  have bound : (centeredDebit 28908 rowFee:ℝ)≤531712170196 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5881 stageAt ceilingAt) 0 6745=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5881 stageAt ceilingAt), 6745

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5881
    stageAt ceilingAt 0 6745=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5881
    0 6745 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29320 29324 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=396) (j:=250) (start:=8409) (headCount:=6745) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29320 29324 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29320 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=396) (marks:=531712170196) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row396

namespace Row397

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row397-head.bin" 6749
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10380169, 1004
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1004=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6749=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1004) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28912

private def rowFee : ℕ → ℕ := fees 28912 8413 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29324 29328 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209329104408 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209329104408 from fiveReceiptSum% 209329104408)

private theorem medium : middleWord rowFee=35994325717 := fiveReceiptSum% 35994325717

private theorem headCost : receiptPart 0 5213 headTerm=162925798090 := fiveMomentPart% 5213, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row397-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28912 rowFee≤531715538135 := by
  have middleCost : middleBudget words 512 28912 1004≤6611441190 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28912 1004≤116854868730 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28912) (d:=1004) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28912) (d:=1004) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28912) (a:=5213) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5213+j=7409+j+1004 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5213+512+j=7921+j+1004 by omega])
  have bound : (centeredDebit 28912 rowFee:ℝ)≤531715538135 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5877 stageAt ceilingAt) 0 6749=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5877 stageAt ceilingAt), 6749

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5877
    stageAt ceilingAt 0 6749=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5877
    0 6749 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29324 29328 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=397) (j:=251) (start:=8413) (headCount:=6749) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29324 29328 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29324 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=397) (marks:=531715538135) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row397

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
