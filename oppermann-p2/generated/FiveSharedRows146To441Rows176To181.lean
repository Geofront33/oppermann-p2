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

namespace Row176

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row176-head.bin" 5865
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4456485, 120
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 120=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5865=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=120) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28028

private def rowFee : ℕ → ℕ := fees 28028 7529 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28440 28444 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208874066617 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208874066617 from fiveReceiptSum% 208874066617)

private theorem medium : middleWord rowFee=35902940782 := fiveReceiptSum% 35902940782

private theorem headCost : receiptPart 0 4329 headTerm=150214532233 := fiveMomentPart% 4329, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row176-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28028 rowFee≤530941082077 := by
  have middleCost : middleBudget words 512 28028 120≤7595010863 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28028 120≤128354531582 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28028) (d:=120) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28028) (d:=120) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28028) (a:=4329) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4329+j=7409+j+120 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4329+512+j=7921+j+120 by omega])
  have bound : (centeredDebit 28028 rowFee:ℝ)≤530941082077 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6761 stageAt ceilingAt) 0 5865=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6761 stageAt ceilingAt), 5865

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6761
    stageAt ceilingAt 0 5865=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6761
    0 5865 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28440 28444 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=176) (j:=30) (start:=7529) (headCount:=5865) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28440 28444 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28440 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=176) (marks:=530941082077) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row176

namespace Row177

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row177-head.bin" 5869
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4482849, 124
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 124=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5869=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=124) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28032

private def rowFee : ℕ → ℕ := fees 28032 7533 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28444 28448 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208876190261 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208876190261 from fiveReceiptSum% 208876190261)

private theorem medium : middleWord rowFee=35903367273 := fiveReceiptSum% 35903367273

private theorem headCost : receiptPart 0 4333 headTerm=150277066257 := fiveMomentPart% 4333, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row177-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28032 rowFee≤530944970852 := by
  have middleCost : middleBudget words 512 28032 124≤7590023974 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28032 124≤128298323087 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28032) (d:=124) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28032) (d:=124) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28032) (a:=4333) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4333+j=7409+j+124 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4333+512+j=7921+j+124 by omega])
  have bound : (centeredDebit 28032 rowFee:ℝ)≤530944970852 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6757 stageAt ceilingAt) 0 5869=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6757 stageAt ceilingAt), 5869

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6757
    stageAt ceilingAt 0 5869=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6757
    0 5869 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28444 28448 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=177) (j:=31) (start:=7533) (headCount:=5869) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28444 28448 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28444 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=177) (marks:=530944970852) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row177

namespace Row178

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row178-head.bin" 5873
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4509217, 128
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 128=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5873=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=128) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28036

private def rowFee : ℕ → ℕ := fees 28036 7537 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28448 28452 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208878313275 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208878313275 from fiveReceiptSum% 208878313275)

private theorem medium : middleWord rowFee=35903793632 := fiveReceiptSum% 35903793632

private theorem headCost : receiptPart 0 4337 headTerm=150339544216 := fiveMomentPart% 4337, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row178-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28036 rowFee≤530948849169 := by
  have middleCost : middleBudget words 512 28036 128≤7585042520 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28036 128≤128242155526 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28036) (d:=128) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28036) (d:=128) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28036) (a:=4337) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4337+j=7409+j+128 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4337+512+j=7921+j+128 by omega])
  have bound : (centeredDebit 28036 rowFee:ℝ)≤530948849169 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6753 stageAt ceilingAt) 0 5873=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6753 stageAt ceilingAt), 5873

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6753
    stageAt ceilingAt 0 5873=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6753
    0 5873 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28448 28452 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=178) (j:=32) (start:=7537) (headCount:=5873) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28448 28452 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28448 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=178) (marks:=530948849169) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row178

namespace Row179

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row179-head.bin" 5877
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4535589, 132
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 132=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5877=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=132) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28040

private def rowFee : ℕ → ℕ := fees 28040 7541 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28452 28456 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208880435677 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208880435677 from fiveReceiptSum% 208880435677)

private theorem medium : middleWord rowFee=35904219877 := fiveReceiptSum% 35904219877

private theorem headCost : receiptPart 0 4341 headTerm=150401966091 := fiveMomentPart% 4341, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row179-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28040 rowFee≤530952716989 := by
  have middleCost : middleBudget words 512 28040 132≤7580066491 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28040 132≤128186028853 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28040) (d:=132) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28040) (d:=132) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28040) (a:=4341) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4341+j=7409+j+132 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4341+512+j=7921+j+132 by omega])
  have bound : (centeredDebit 28040 rowFee:ℝ)≤530952716989 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6749 stageAt ceilingAt) 0 5877=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6749 stageAt ceilingAt), 5877

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6749
    stageAt ceilingAt 0 5877=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6749
    0 5877 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28452 28456 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=179) (j:=33) (start:=7541) (headCount:=5877) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28452 28456 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28452 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=179) (marks:=530952716989) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row179

namespace Row180

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row180-head.bin" 5881
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4561965, 136
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 136=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5881=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=136) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28044

private def rowFee : ℕ → ℕ := fees 28044 7545 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28456 28460 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208882557509 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208882557509 from fiveReceiptSum% 208882557509)

private theorem medium : middleWord rowFee=35904646003 := fiveReceiptSum% 35904646003

private theorem headCost : receiptPart 0 4345 headTerm=150464332116 := fiveMomentPart% 4345, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row180-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28044 rowFee≤530956574533 := by
  have middleCost : middleBudget words 512 28044 136≤7575095880 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28044 136≤128129943025 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28044) (d:=136) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28044) (d:=136) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28044) (a:=4345) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4345+j=7409+j+136 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4345+512+j=7921+j+136 by omega])
  have bound : (centeredDebit 28044 rowFee:ℝ)≤530956574533 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6745 stageAt ceilingAt) 0 5881=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6745 stageAt ceilingAt), 5881

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6745
    stageAt ceilingAt 0 5881=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6745
    0 5881 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28456 28460 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=180) (j:=34) (start:=7545) (headCount:=5881) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28456 28460 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28456 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=180) (marks:=530956574533) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row180

namespace Row181

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row181-head.bin" 5885
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4588345, 140
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 140=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5885=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=140) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28048

private def rowFee : ℕ → ℕ := fees 28048 7549 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28460 28464 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208884678711 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208884678711 from fiveReceiptSum% 208884678711)

private theorem medium : middleWord rowFee=35905071996 := fiveReceiptSum% 35905071996

private theorem headCost : receiptPart 0 4349 headTerm=150526642265 := fiveMomentPart% 4349, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row181-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28048 rowFee≤530960421647 := by
  have middleCost : middleBudget words 512 28048 140≤7570130677 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28048 140≤128073897998 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28048) (d:=140) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28048) (d:=140) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28048) (a:=4349) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4349+j=7409+j+140 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4349+512+j=7921+j+140 by omega])
  have bound : (centeredDebit 28048 rowFee:ℝ)≤530960421647 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6741 stageAt ceilingAt) 0 5885=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6741 stageAt ceilingAt), 5885

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6741
    stageAt ceilingAt 0 5885=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6741
    0 5885 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28460 28464 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=181) (j:=35) (start:=7549) (headCount:=5885) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28460 28464 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28460 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=181) (marks:=530960421647) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row181

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
