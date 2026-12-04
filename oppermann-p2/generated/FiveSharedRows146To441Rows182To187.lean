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

namespace Row182

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row182-head.bin" 5889
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4614729, 144
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 144=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5889=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=144) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28052

private def rowFee : ℕ → ℕ := fees 28052 7553 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28464 28468 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208886799325 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208886799325 from fiveReceiptSum% 208886799325)

private theorem medium : middleWord rowFee=35905497879 := fiveReceiptSum% 35905497879

private theorem headCost : receiptPart 0 4353 headTerm=150588896671 := fiveMomentPart% 4353, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row182-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28052 rowFee≤530964258475 := by
  have middleCost : middleBudget words 512 28052 144≤7565170874 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28052 144≤128017893726 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28052) (d:=144) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28052) (d:=144) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28052) (a:=4353) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4353+j=7409+j+144 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4353+512+j=7921+j+144 by omega])
  have bound : (centeredDebit 28052 rowFee:ℝ)≤530964258475 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6737 stageAt ceilingAt) 0 5889=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6737 stageAt ceilingAt), 5889

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6737
    stageAt ceilingAt 0 5889=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6737
    0 5889 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28464 28468 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=182) (j:=36) (start:=7553) (headCount:=5889) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28464 28468 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28464 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=182) (marks:=530964258475) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row182

namespace Row183

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row183-head.bin" 5893
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4641117, 148
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 148=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5893=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=148) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28056

private def rowFee : ℕ → ℕ := fees 28056 7557 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28468 28472 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208888919316 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208888919316 from fiveReceiptSum% 208888919316)

private theorem medium : middleWord rowFee=35905923639 := fiveReceiptSum% 35905923639

private theorem headCost : receiptPart 0 4357 headTerm=150651095453 := fiveMomentPart% 4357, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row183-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28056 rowFee≤530968085038 := by
  have middleCost : middleBudget words 512 28056 148≤7560216463 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28056 148≤127961930167 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28056) (d:=148) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28056) (d:=148) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28056) (a:=4357) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4357+j=7409+j+148 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4357+512+j=7921+j+148 by omega])
  have bound : (centeredDebit 28056 rowFee:ℝ)≤530968085038 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6733 stageAt ceilingAt) 0 5893=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6733 stageAt ceilingAt), 5893

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6733
    stageAt ceilingAt 0 5893=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6733
    0 5893 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28468 28472 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=183) (j:=37) (start:=7557) (headCount:=5893) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28468 28472 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28468 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=183) (marks:=530968085038) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row183

namespace Row184

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row184-head.bin" 5897
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4667509, 152
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 152=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5897=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=152) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28060

private def rowFee : ℕ → ℕ := fees 28060 7561 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28472 28476 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208891038713 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208891038713 from fiveReceiptSum% 208891038713)

private theorem medium : middleWord rowFee=35906349271 := fiveReceiptSum% 35906349271

private theorem headCost : receiptPart 0 4361 headTerm=150713238657 := fiveMomentPart% 4361, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row184-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28060 rowFee≤530971901352 := by
  have middleCost : middleBudget words 512 28060 152≤7555267435 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28060 152≤127906007276 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28060) (d:=152) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28060) (d:=152) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28060) (a:=4361) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4361+j=7409+j+152 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4361+512+j=7921+j+152 by omega])
  have bound : (centeredDebit 28060 rowFee:ℝ)≤530971901352 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6729 stageAt ceilingAt) 0 5897=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6729 stageAt ceilingAt), 5897

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6729
    stageAt ceilingAt 0 5897=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6729
    0 5897 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28472 28476 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=184) (j:=38) (start:=7561) (headCount:=5897) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28472 28476 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28472 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=184) (marks:=530971901352) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row184

namespace Row185

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row185-head.bin" 5901
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4693905, 156
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 156=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5901=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=156) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28064

private def rowFee : ℕ → ℕ := fees 28064 7565 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28476 28480 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208893157512 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208893157512 from fiveReceiptSum% 208893157512)

private theorem medium : middleWord rowFee=35906774790 := fiveReceiptSum% 35906774790

private theorem headCost : receiptPart 0 4365 headTerm=150775326434 := fiveMomentPart% 4365, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row185-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28064 rowFee≤530975707528 := by
  have middleCost : middleBudget words 512 28064 156≤7550323782 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28064 156≤127850125010 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28064) (d:=156) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28064) (d:=156) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28064) (a:=4365) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4365+j=7409+j+156 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4365+512+j=7921+j+156 by omega])
  have bound : (centeredDebit 28064 rowFee:ℝ)≤530975707528 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6725 stageAt ceilingAt) 0 5901=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6725 stageAt ceilingAt), 5901

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6725
    stageAt ceilingAt 0 5901=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6725
    0 5901 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28476 28480 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=185) (j:=39) (start:=7565) (headCount:=5901) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28476 28480 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28476 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=185) (marks:=530975707528) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row185

namespace Row186

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row186-head.bin" 5905
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4720305, 160
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 160=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5905=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=160) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28068

private def rowFee : ℕ → ℕ := fees 28068 7569 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28480 28484 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208895275697 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208895275697 from fiveReceiptSum% 208895275697)

private theorem medium : middleWord rowFee=35907200188 := fiveReceiptSum% 35907200188

private theorem headCost : receiptPart 0 4369 headTerm=150837358958 := fiveMomentPart% 4369, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row186-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28068 rowFee≤530979503663 := by
  have middleCost : middleBudget words 512 28068 160≤7545385496 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28068 160≤127794283324 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28068) (d:=160) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28068) (d:=160) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28068) (a:=4369) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4369+j=7409+j+160 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4369+512+j=7921+j+160 by omega])
  have bound : (centeredDebit 28068 rowFee:ℝ)≤530979503663 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6721 stageAt ceilingAt) 0 5905=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6721 stageAt ceilingAt), 5905

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6721
    stageAt ceilingAt 0 5905=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6721
    0 5905 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28480 28484 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=186) (j:=40) (start:=7569) (headCount:=5905) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28480 28484 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28480 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=186) (marks:=530979503663) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row186

namespace Row187

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row187-head.bin" 5909
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4746709, 164
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 164=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5909=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=164) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28072

private def rowFee : ℕ → ℕ := fees 28072 7573 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28484 28488 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208897393278 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208897393278 from fiveReceiptSum% 208897393278)

private theorem medium : middleWord rowFee=35907625458 := fiveReceiptSum% 35907625458

private theorem headCost : receiptPart 0 4373 headTerm=150899336234 := fiveMomentPart% 4373, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row187-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28072 rowFee≤530983289714 := by
  have middleCost : middleBudget words 512 28072 164≤7540452568 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28072 164≤127738482176 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28072) (d:=164) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28072) (d:=164) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28072) (a:=4373) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4373+j=7409+j+164 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4373+512+j=7921+j+164 by omega])
  have bound : (centeredDebit 28072 rowFee:ℝ)≤530983289714 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6717 stageAt ceilingAt) 0 5909=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6717 stageAt ceilingAt), 5909

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6717
    stageAt ceilingAt 0 5909=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6717
    0 5909 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28484 28488 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=187) (j:=41) (start:=7573) (headCount:=5909) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28484 28488 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28484 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=187) (marks:=530983289714) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row187

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
