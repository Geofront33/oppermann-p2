import OppermannP2.Analytic.TailA8NoPsiReplay
import FiveAffineHeadPilotClaims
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


private def affineBase : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/base.bin" 5745
private def affineSlope : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/slope.bin" 5745

private def affineHead (j height k : ℕ) : ℕ :=
  up (affineBase.fee k+j*affineSlope.fee k) (5*height)


namespace PilotRow146

private def head (k : ℕ) : ℕ :=
  affineHead 0 27908 k
private def suffixTape : ℕ := 0
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 0=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5745=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=0) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head (1664+j)*27908

private def rowFee : ℕ → ℕ := fees 27908 7409 512 head bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28320 28324 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208810074574 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208810074574 from fiveReceiptSum% 208810074574)

private theorem medium : middleWord rowFee=35890089330 := fiveReceiptSum% 35890089330

private theorem headCost : receiptPart 0 4209 headTerm=148311910606 := fiveMomentPart% 4209, headTerm, "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row146-chunks.txt", 0

private theorem debitBound : centeredDebit 27908 rowFee≤530819304420 := by
  have middleCost : middleBudget words 512 27908 0≤7747187308 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27908 0≤130060042602 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27908) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27908) (d:=0) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27908) (a:=4209) (b:=512) (c:=19987) head bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4209+j=7409+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4209+512+j=7921+j+0 by omega])
  have bound : (centeredDebit 27908 rowFee:ℝ)≤530819304420 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6881 stageAt ceilingAt) 0 5745=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6881 stageAt ceilingAt), 5745

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6881
    stageAt ceilingAt 0 5745=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6881
    0 5745 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28320 28324 cap rowFee rowStage LimitArchive.limits=true :=
  FiveAffineHeadPilot.check_row_at (i:=146) (j:=0) (start:=7409) (headCount:=5745) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28320 28324 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28320 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=146) (marks:=530819304420) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel


#print axioms holds
end PilotRow146

namespace PilotRow147

private def suffixPrice : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row147-suffix.bin" 4
private def head (k : ℕ) : ℕ :=
  if k < 7409 then affineHead 1 27912 k else suffixPrice.get (k-7409)
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3693669, 4
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 4=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5749=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=4) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head (1664+j)*27912

private def rowFee : ℕ → ℕ := fees 27912 7413 512 head bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28324 28328 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208812216511 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208812216511 from fiveReceiptSum% 208812216511)

private theorem medium : middleWord rowFee=35890519488 := fiveReceiptSum% 35890519488

private theorem headCost : receiptPart 0 4213 headTerm=148376175484 := fiveMomentPart% 4213, headTerm, "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row147-chunks.txt", 0

private theorem debitBound : centeredDebit 27912 rowFee≤530823530031 := by
  have middleCost : middleBudget words 512 27912 4≤7742033351 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27912 4≤130002585197 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27912) (d:=4) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27912) (d:=4) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27912) (a:=4213) (b:=512) (c:=19987) head bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4213+j=7409+j+4 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4213+512+j=7921+j+4 by omega])
  have bound : (centeredDebit 27912 rowFee:ℝ)≤530823530031 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6877 stageAt ceilingAt) 0 5749=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6877 stageAt ceilingAt), 5749

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6877
    stageAt ceilingAt 0 5749=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6877
    0 5749 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28324 28328 cap rowFee rowStage LimitArchive.limits=true :=
  FiveAffineHeadPilot.check_row_at (i:=147) (j:=1) (start:=7413) (headCount:=5749) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28324 28328 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28324 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=147) (marks:=530823530031) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel


#print axioms holds
end PilotRow147

namespace PilotRow148

private def suffixPrice : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row148-suffix.bin" 8
private def head (k : ℕ) : ℕ :=
  if k < 7409 then affineHead 2 27916 k else suffixPrice.get (k-7409)
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3719917, 8
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 8=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5753=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=8) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head (1664+j)*27916

private def rowFee : ℕ → ℕ := fees 27916 7417 512 head bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28328 28332 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208814357834 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208814357834 from fiveReceiptSum% 208814357834)

private theorem medium : middleWord rowFee=35890949528 := fiveReceiptSum% 35890949528

private theorem headCost : receiptPart 0 4217 headTerm=148440382341 := fiveMomentPart% 4217, headTerm, "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row148-chunks.txt", 0

private theorem debitBound : centeredDebit 27916 rowFee≤530827744879 := by
  have middleCost : middleBudget words 512 27916 8≤7736885092 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27916 8≤129945170084 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27916) (d:=8) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27916) (d:=8) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27916) (a:=4217) (b:=512) (c:=19987) head bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4217+j=7409+j+8 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4217+512+j=7921+j+8 by omega])
  have bound : (centeredDebit 27916 rowFee:ℝ)≤530827744879 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6873 stageAt ceilingAt) 0 5753=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6873 stageAt ceilingAt), 5753

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6873
    stageAt ceilingAt 0 5753=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6873
    0 5753 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28328 28332 cap rowFee rowStage LimitArchive.limits=true :=
  FiveAffineHeadPilot.check_row_at (i:=148) (j:=2) (start:=7417) (headCount:=5753) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28328 28332 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28328 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=148) (marks:=530827744879) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel


#print axioms holds
end PilotRow148

namespace PilotRow149

private def suffixPrice : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row149-suffix.bin" 12
private def head (k : ℕ) : ℕ :=
  if k < 7409 then affineHead 3 27920 k else suffixPrice.get (k-7409)
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3746169, 12
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 12=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5757=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=12) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head (1664+j)*27920

private def rowFee : ℕ → ℕ := fees 27920 7421 512 head bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28332 28336 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208816498543 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208816498543 from fiveReceiptSum% 208816498543)

private theorem medium : middleWord rowFee=35891379443 := fiveReceiptSum% 35891379443

private theorem headCost : receiptPart 0 4221 headTerm=148504529335 := fiveMomentPart% 4221, headTerm, "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row149-chunks.txt", 0

private theorem debitBound : centeredDebit 27920 rowFee≤530831947060 := by
  have middleCost : middleBudget words 512 27920 12≤7731742522 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27920 12≤129887797217 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27920) (d:=12) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27920) (d:=12) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27920) (a:=4221) (b:=512) (c:=19987) head bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4221+j=7409+j+12 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4221+512+j=7921+j+12 by omega])
  have bound : (centeredDebit 27920 rowFee:ℝ)≤530831947060 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6869 stageAt ceilingAt) 0 5757=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6869 stageAt ceilingAt), 5757

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6869
    stageAt ceilingAt 0 5757=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6869
    0 5757 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28332 28336 cap rowFee rowStage LimitArchive.limits=true :=
  FiveAffineHeadPilot.check_row_at (i:=149) (j:=3) (start:=7421) (headCount:=5757) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28332 28336 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28332 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=149) (marks:=530831947060) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel


#print axioms holds
end PilotRow149

namespace PilotRow150

private def suffixPrice : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row150-suffix.bin" 16
private def head (k : ℕ) : ℕ :=
  if k < 7409 then affineHead 4 27924 k else suffixPrice.get (k-7409)
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3772425, 16
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 16=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5761=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=16) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head (1664+j)*27924

private def rowFee : ℕ → ℕ := fees 27924 7425 512 head bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28336 28340 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208818638643 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208818638643 from fiveReceiptSum% 208818638643)

private theorem medium : middleWord rowFee=35891809240 := fiveReceiptSum% 35891809240

private theorem headCost : receiptPart 0 4225 headTerm=148568616184 := fiveMomentPart% 4225, headTerm, "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row150-chunks.txt", 0

private theorem debitBound : centeredDebit 27924 rowFee≤530836136248 := by
  have middleCost : middleBudget words 512 27924 16≤7726605631 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27924 16≤129830466550 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27924) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27924) (d:=16) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27924) (a:=4225) (b:=512) (c:=19987) head bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4225+j=7409+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4225+512+j=7921+j+16 by omega])
  have bound : (centeredDebit 27924 rowFee:ℝ)≤530836136248 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6865 stageAt ceilingAt) 0 5761=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6865 stageAt ceilingAt), 5761

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6865
    stageAt ceilingAt 0 5761=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6865
    0 5761 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28336 28340 cap rowFee rowStage LimitArchive.limits=true :=
  FiveAffineHeadPilot.check_row_at (i:=150) (j:=4) (start:=7425) (headCount:=5761) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28336 28340 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28336 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=150) (marks:=530836136248) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel


#print axioms holds
end PilotRow150

namespace PilotRow151

private def suffixPrice : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row151-suffix.bin" 20
private def head (k : ℕ) : ℕ :=
  if k < 7409 then affineHead 5 27928 k else suffixPrice.get (k-7409)
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3798685, 20
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 20=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5765=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=20) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head (1664+j)*27928

private def rowFee : ℕ → ℕ := fees 27928 7429 512 head bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28340 28344 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208820778111 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208820778111 from fiveReceiptSum% 208820778111)

private theorem medium : middleWord rowFee=35892238906 := fiveReceiptSum% 35892238906

private theorem headCost : receiptPart 0 4229 headTerm=148632643040 := fiveMomentPart% 4229, headTerm, "data/handoff-2026-12-03/five/narrow-affine-head-pilot/row151-chunks.txt", 0

private theorem debitBound : centeredDebit 27928 rowFee≤530840312506 := by
  have middleCost : middleBudget words 512 27928 20≤7721474411 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 27928 20≤129773178038 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27928) (d:=20) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=27928) (d:=20) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27928) (a:=4229) (b:=512) (c:=19987) head bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4229+j=7409+j+20 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4229+512+j=7921+j+20 by omega])
  have bound : (centeredDebit 27928 rowFee:ℝ)≤530840312506 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6861 stageAt ceilingAt) 0 5765=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6861 stageAt ceilingAt), 5765

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6861
    stageAt ceilingAt 0 5765=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6861
    0 5765 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28340 28344 cap rowFee rowStage LimitArchive.limits=true :=
  FiveAffineHeadPilot.check_row_at (i:=151) (j:=5) (start:=7429) (headCount:=5765) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28340 28344 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28340 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=151) (marks:=530840312506) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel


#print axioms holds
end PilotRow151

end FiveSharedRows146To441
