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

namespace Row428

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row428-head.bin" 6873
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11226717, 1128
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1128=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6873=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1128) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29036

private def rowFee : ℕ → ℕ := fees 29036 8537 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29448 29452 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209390717389 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209390717389 from fiveReceiptSum% 209390717389)

private theorem medium : middleWord rowFee=36006699432 := fiveReceiptSum% 36006699432

private theorem headCost : receiptPart 0 5337 headTerm=164554005847 := fiveMomentPart% 5337, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row428-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29036 rowFee≤531819486852 := by
  have middleCost : middleBudget words 512 29036 1128≤6490306568 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29036 1128≤115377757616 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29036) (d:=1128) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29036) (d:=1128) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29036) (a:=5337) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5337+j=7409+j+1128 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5337+512+j=7921+j+1128 by omega])
  have bound : (centeredDebit 29036 rowFee:ℝ)≤531819486852 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5753 stageAt ceilingAt) 0 6873=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5753 stageAt ceilingAt), 6873

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5753
    stageAt ceilingAt 0 6873=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5753
    0 6873 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29448 29452 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=428) (j:=282) (start:=8537) (headCount:=6873) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29448 29452 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29448 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=428) (marks:=531819486852) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row428

namespace Row429

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row429-head.bin" 6877
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11254089, 1132
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1132=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6877=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1132) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29040

private def rowFee : ℕ → ℕ := fees 29040 8541 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29452 29456 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209392696136 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209392696136 from fiveReceiptSum% 209392696136)

private theorem medium : middleWord rowFee=36007096819 := fiveReceiptSum% 36007096819

private theorem headCost : receiptPart 0 5341 headTerm=164605950682 := fiveMomentPart% 5341, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row429-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29040 rowFee≤531822823074 := by
  have middleCost : middleBudget words 512 29040 1132≤6486459867 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29040 1132≤115330619570 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29040) (d:=1132) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29040) (d:=1132) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29040) (a:=5341) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5341+j=7409+j+1132 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5341+512+j=7921+j+1132 by omega])
  have bound : (centeredDebit 29040 rowFee:ℝ)≤531822823074 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5749 stageAt ceilingAt) 0 6877=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5749 stageAt ceilingAt), 6877

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5749
    stageAt ceilingAt 0 6877=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5749
    0 6877 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29452 29456 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=429) (j:=283) (start:=8541) (headCount:=6877) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29452 29456 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29452 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=429) (marks:=531822823074) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row429

namespace Row430

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row430-head.bin" 6881
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11281465, 1136
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1136=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6881=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1136) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29044

private def rowFee : ℕ → ℕ := fees 29044 8545 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29456 29460 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209394674341 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209394674341 from fiveReceiptSum% 209394674341)

private theorem medium : middleWord rowFee=36007494101 := fiveReceiptSum% 36007494101

private theorem headCost : receiptPart 0 5345 headTerm=164657862323 := fiveMomentPart% 5345, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row430-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29044 rowFee≤531826160774 := by
  have middleCost : middleBudget words 512 29044 1136≤6482616911 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29044 1136≤115283513098 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29044) (d:=1136) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29044) (d:=1136) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29044) (a:=5345) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5345+j=7409+j+1136 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5345+512+j=7921+j+1136 by omega])
  have bound : (centeredDebit 29044 rowFee:ℝ)≤531826160774 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5745 stageAt ceilingAt) 0 6881=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5745 stageAt ceilingAt), 6881

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5745
    stageAt ceilingAt 0 6881=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5745
    0 6881 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29456 29460 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=430) (j:=284) (start:=8545) (headCount:=6881) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29456 29460 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29456 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=430) (marks:=531826160774) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row430

namespace Row431

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row431-head.bin" 6885
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11308845, 1140
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1140=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6885=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1140) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29048

private def rowFee : ℕ → ℕ := fees 29048 8549 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29460 29464 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209396652022 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209396652022 from fiveReceiptSum% 209396652022)

private theorem medium : middleWord rowFee=36007891275 := fiveReceiptSum% 36007891275

private theorem headCost : receiptPart 0 5349 headTerm=164709740121 := fiveMomentPart% 5349, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row431-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29048 rowFee≤531829499283 := by
  have middleCost : middleBudget words 512 29048 1140≤6478777696 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29048 1140≤115236438169 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29048) (d:=1140) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29048) (d:=1140) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29048) (a:=5349) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5349+j=7409+j+1140 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5349+512+j=7921+j+1140 by omega])
  have bound : (centeredDebit 29048 rowFee:ℝ)≤531829499283 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5741 stageAt ceilingAt) 0 6885=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5741 stageAt ceilingAt), 6885

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5741
    stageAt ceilingAt 0 6885=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5741
    0 6885 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29460 29464 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=431) (j:=285) (start:=8549) (headCount:=6885) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29460 29464 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29460 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=431) (marks:=531829499283) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row431

namespace Row432

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row432-head.bin" 6889
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11336229, 1144
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1144=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6889=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1144) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29052

private def rowFee : ℕ → ℕ := fees 29052 8553 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29464 29468 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209398629151 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209398629151 from fiveReceiptSum% 209398629151)

private theorem medium : middleWord rowFee=36008288341 := fiveReceiptSum% 36008288341

private theorem headCost : receiptPart 0 5353 headTerm=164761575622 := fiveMomentPart% 5353, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row432-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29052 rowFee≤531832830082 := by
  have middleCost : middleBudget words 512 29052 1144≤6474942216 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29052 1144≤115189394752 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29052) (d:=1144) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29052) (d:=1144) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29052) (a:=5353) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5353+j=7409+j+1144 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5353+512+j=7921+j+1144 by omega])
  have bound : (centeredDebit 29052 rowFee:ℝ)≤531832830082 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5737 stageAt ceilingAt) 0 6889=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5737 stageAt ceilingAt), 6889

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5737
    stageAt ceilingAt 0 6889=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5737
    0 6889 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29464 29468 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=432) (j:=286) (start:=8553) (headCount:=6889) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29464 29468 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29464 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=432) (marks:=531832830082) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row432

namespace Row433

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row433-head.bin" 6893
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11363617, 1148
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1148=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6893=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1148) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29056

private def rowFee : ℕ → ℕ := fees 29056 8557 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29468 29472 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209400605703 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209400605703 from fiveReceiptSum% 209400605703)

private theorem medium : middleWord rowFee=36008685294 := fiveReceiptSum% 36008685294

private theorem headCost : receiptPart 0 5357 headTerm=164813378032 := fiveMomentPart% 5357, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row433-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29056 rowFee≤531836162313 := by
  have middleCost : middleBudget words 512 29056 1148≤6471110467 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29056 1148≤115142382817 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29056) (d:=1148) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29056) (d:=1148) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29056) (a:=5357) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5357+j=7409+j+1148 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5357+512+j=7921+j+1148 by omega])
  have bound : (centeredDebit 29056 rowFee:ℝ)≤531836162313 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5733 stageAt ceilingAt) 0 6893=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5733 stageAt ceilingAt), 6893

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5733
    stageAt ceilingAt 0 6893=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5733
    0 6893 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29468 29472 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=433) (j:=287) (start:=8557) (headCount:=6893) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29468 29472 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29468 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=433) (marks:=531836162313) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row433

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
