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

namespace Row356

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row356-head.bin" 6585
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9266445, 840
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 840=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6585=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=840) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28748

private def rowFee : ℕ → ℕ := fees 28748 8249 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29160 29164 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209246799914 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209246799914 from fiveReceiptSum% 209246799914)

private theorem medium : middleWord rowFee=35977796550 := fiveReceiptSum% 35977796550

private theorem headCost : receiptPart 0 5049 headTerm=160717789129 := fiveMomentPart% 5049, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row356-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28748 rowFee≤531576582272 := by
  have middleCost : middleBudget words 512 28748 840≤6777463191 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28748 840≤118856733488 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28748) (d:=840) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28748) (d:=840) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28748) (a:=5049) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5049+j=7409+j+840 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5049+512+j=7921+j+840 by omega])
  have bound : (centeredDebit 28748 rowFee:ℝ)≤531576582272 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6041 stageAt ceilingAt) 0 6585=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6041 stageAt ceilingAt), 6585

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6041
    stageAt ceilingAt 0 6585=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6041
    0 6585 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29160 29164 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=356) (j:=210) (start:=8249) (headCount:=6585) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29160 29164 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29160 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=356) (marks:=531576582272) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row356

namespace Row357

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row357-head.bin" 6589
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9293529, 844
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 844=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6589=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=844) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28752

private def rowFee : ℕ → ℕ := fees 28752 8253 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29164 29168 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209248818529 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209248818529 from fiveReceiptSum% 209248818529)

private theorem medium : middleWord rowFee=35978201940 := fiveReceiptSum% 35978201940

private theorem headCost : receiptPart 0 5053 headTerm=160772399758 := fiveMomentPart% 5053, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row357-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28752 rowFee≤531579990586 := by
  have middleCost : middleBudget words 512 28752 844≤6773332443 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28752 844≤118807237916 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28752) (d:=844) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28752) (d:=844) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28752) (a:=5053) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5053+j=7409+j+844 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5053+512+j=7921+j+844 by omega])
  have bound : (centeredDebit 28752 rowFee:ℝ)≤531579990586 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6037 stageAt ceilingAt) 0 6589=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6037 stageAt ceilingAt), 6589

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6037
    stageAt ceilingAt 0 6589=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6037
    0 6589 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29164 29168 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=357) (j:=211) (start:=8253) (headCount:=6589) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29164 29168 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29164 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=357) (marks:=531579990586) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row357

namespace Row358

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row358-head.bin" 6593
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9320617, 848
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 848=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6593=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=848) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28756

private def rowFee : ℕ → ℕ := fees 28756 8257 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29168 29172 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209250836544 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209250836544 from fiveReceiptSum% 209250836544)

private theorem medium : middleWord rowFee=35978607218 := fiveReceiptSum% 35978607218

private theorem headCost : receiptPart 0 5057 headTerm=160826974502 := fiveMomentPart% 5057, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row358-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28756 rowFee≤531583400369 := by
  have middleCost : middleBudget words 512 28756 848≤6769205842 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28756 848≤118757776263 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28756) (d:=848) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28756) (d:=848) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28756) (a:=5057) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5057+j=7409+j+848 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5057+512+j=7921+j+848 by omega])
  have bound : (centeredDebit 28756 rowFee:ℝ)≤531583400369 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6033 stageAt ceilingAt) 0 6593=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6033 stageAt ceilingAt), 6593

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6033
    stageAt ceilingAt 0 6593=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6033
    0 6593 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29168 29172 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=358) (j:=212) (start:=8257) (headCount:=6593) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29168 29172 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29168 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=358) (marks:=531583400369) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row358

namespace Row359

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row359-head.bin" 6597
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9347709, 852
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 852=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6597=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=852) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28760

private def rowFee : ℕ → ℕ := fees 28760 8261 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29172 29176 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209252854016 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209252854016 from fiveReceiptSum% 209252854016)

private theorem medium : middleWord rowFee=35979012391 := fiveReceiptSum% 35979012391

private theorem headCost : receiptPart 0 5061 headTerm=160881512753 := fiveMomentPart% 5061, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row359-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28760 rowFee≤531586811038 := by
  have middleCost : middleBudget words 512 28760 852≤6765083384 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28760 852≤118708348494 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28760) (d:=852) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28760) (d:=852) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28760) (a:=5061) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5061+j=7409+j+852 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5061+512+j=7921+j+852 by omega])
  have bound : (centeredDebit 28760 rowFee:ℝ)≤531586811038 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6029 stageAt ceilingAt) 0 6597=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6029 stageAt ceilingAt), 6597

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6029
    stageAt ceilingAt 0 6597=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6029
    0 6597 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29172 29176 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=359) (j:=213) (start:=8261) (headCount:=6597) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29172 29176 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29172 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=359) (marks:=531586811038) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row359

namespace Row360

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row360-head.bin" 6601
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9374805, 856
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 856=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6601=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=856) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28764

private def rowFee : ℕ → ℕ := fees 28764 8265 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29176 29180 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209254870936 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209254870936 from fiveReceiptSum% 209254870936)

private theorem medium : middleWord rowFee=35979417444 := fiveReceiptSum% 35979417444

private theorem headCost : receiptPart 0 5065 headTerm=160936005802 := fiveMomentPart% 5065, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row360-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28764 rowFee≤531590213818 := by
  have middleCost : middleBudget words 512 28764 856≤6760965061 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28764 856≤118658954575 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28764) (d:=856) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28764) (d:=856) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28764) (a:=5065) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5065+j=7409+j+856 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5065+512+j=7921+j+856 by omega])
  have bound : (centeredDebit 28764 rowFee:ℝ)≤531590213818 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6025 stageAt ceilingAt) 0 6601=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6025 stageAt ceilingAt), 6601

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6025
    stageAt ceilingAt 0 6601=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6025
    0 6601 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29176 29180 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=360) (j:=214) (start:=8265) (headCount:=6601) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29176 29180 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29176 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=360) (marks:=531590213818) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row360

namespace Row361

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row361-head.bin" 6605
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9401905, 860
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 860=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6605=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=860) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28768

private def rowFee : ℕ → ℕ := fees 28768 8269 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29180 29184 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209256887295 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209256887295 from fiveReceiptSum% 209256887295)

private theorem medium : middleWord rowFee=35979822392 := fiveReceiptSum% 35979822392

private theorem headCost : receiptPart 0 5069 headTerm=160990463035 := fiveMomentPart% 5069, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row361-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28768 rowFee≤531593618063 := by
  have middleCost : middleBudget words 512 28768 860≤6756850868 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28768 860≤118609594473 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28768) (d:=860) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28768) (d:=860) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28768) (a:=5069) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5069+j=7409+j+860 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5069+512+j=7921+j+860 by omega])
  have bound : (centeredDebit 28768 rowFee:ℝ)≤531593618063 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6021 stageAt ceilingAt) 0 6605=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6021 stageAt ceilingAt), 6605

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6021
    stageAt ceilingAt 0 6605=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6021
    0 6605 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29180 29184 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=361) (j:=215) (start:=8269) (headCount:=6605) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29180 29184 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29180 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=361) (marks:=531593618063) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row361

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
