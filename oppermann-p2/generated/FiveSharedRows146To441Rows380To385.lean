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

namespace Row380

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row380-head.bin" 6681
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9917565, 936
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 936=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6681=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=936) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28844

private def rowFee : ℕ → ℕ := fees 28844 8345 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29256 29260 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209295091724 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209295091724 from fiveReceiptSum% 209295091724)

private theorem medium : middleWord rowFee=35987494969 := fiveReceiptSum% 35987494969

private theorem headCost : receiptPart 0 5145 headTerm=162017951198 := fiveMomentPart% 5145, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row380-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28844 rowFee≤531658128566 := by
  have middleCost : middleBudget words 512 28844 936≤6679458046 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28844 936≤117678132629 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28844) (d:=936) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28844) (d:=936) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28844) (a:=5145) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5145+j=7409+j+936 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5145+512+j=7921+j+936 by omega])
  have bound : (centeredDebit 28844 rowFee:ℝ)≤531658128566 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5945 stageAt ceilingAt) 0 6681=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5945 stageAt ceilingAt), 6681

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5945
    stageAt ceilingAt 0 6681=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5945
    0 6681 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29256 29260 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=380) (j:=234) (start:=8345) (headCount:=6681) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29256 29260 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29256 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=380) (marks:=531658128566) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row380

namespace Row381

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row381-head.bin" 6685
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9944745, 940
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 940=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6685=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=940) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28848

private def rowFee : ℕ → ℕ := fees 28848 8349 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29260 29264 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209297096925 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209297096925 from fiveReceiptSum% 209297096925)

private theorem medium : middleWord rowFee=35987897667 := fiveReceiptSum% 35987897667

private theorem headCost : receiptPart 0 5149 headTerm=162071650994 := fiveMomentPart% 5149, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row381-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28848 rowFee≤531661512572 := by
  have middleCost : middleBudget words 512 28848 940≤6675425219 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28848 940≤117629441767 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28848) (d:=940) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28848) (d:=940) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28848) (a:=5149) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5149+j=7409+j+940 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5149+512+j=7921+j+940 by omega])
  have bound : (centeredDebit 28848 rowFee:ℝ)≤531661512572 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5941 stageAt ceilingAt) 0 6685=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5941 stageAt ceilingAt), 6685

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5941
    stageAt ceilingAt 0 6685=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5941
    0 6685 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29260 29264 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=381) (j:=235) (start:=8349) (headCount:=6685) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29260 29264 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29260 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=381) (marks:=531661512572) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row381

namespace Row382

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row382-head.bin" 6689
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9971929, 944
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 944=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6689=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=944) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28852

private def rowFee : ℕ → ℕ := fees 28852 8353 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29264 29268 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209299101552 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209299101552 from fiveReceiptSum% 209299101552)

private theorem medium : middleWord rowFee=35988300253 := fiveReceiptSum% 35988300253

private theorem headCost : receiptPart 0 5153 headTerm=162125315911 := fiveMomentPart% 5153, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row382-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28852 rowFee≤531664898131 := by
  have middleCost : middleBudget words 512 28852 944≤6671396400 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28852 944≤117580784015 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28852) (d:=944) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28852) (d:=944) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28852) (a:=5153) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5153+j=7409+j+944 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5153+512+j=7921+j+944 by omega])
  have bound : (centeredDebit 28852 rowFee:ℝ)≤531664898131 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5937 stageAt ceilingAt) 0 6689=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5937 stageAt ceilingAt), 6689

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5937
    stageAt ceilingAt 0 6689=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5937
    0 6689 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29264 29268 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=382) (j:=236) (start:=8353) (headCount:=6689) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29264 29268 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29264 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=382) (marks:=531664898131) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row382

namespace Row383

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row383-head.bin" 6693
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9999117, 948
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 948=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6693=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=948) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28856

private def rowFee : ℕ → ℕ := fees 28856 8357 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29268 29272 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209301105623 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209301105623 from fiveReceiptSum% 209301105623)

private theorem medium : middleWord rowFee=35988702729 := fiveReceiptSum% 35988702729

private theorem headCost : receiptPart 0 5157 headTerm=162178945191 := fiveMomentPart% 5157, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row383-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28856 rowFee≤531668284469 := by
  have middleCost : middleBudget words 512 28856 948≤6667371583 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28856 948≤117532159343 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28856) (d:=948) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28856) (d:=948) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28856) (a:=5157) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5157+j=7409+j+948 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5157+512+j=7921+j+948 by omega])
  have bound : (centeredDebit 28856 rowFee:ℝ)≤531668284469 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5933 stageAt ceilingAt) 0 6693=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5933 stageAt ceilingAt), 6693

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5933
    stageAt ceilingAt 0 6693=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5933
    0 6693 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29268 29272 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=383) (j:=237) (start:=8357) (headCount:=6693) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29268 29272 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29268 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=383) (marks:=531668284469) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row383

namespace Row384

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row384-head.bin" 6697
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10026309, 952
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 952=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6697=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=952) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28860

private def rowFee : ℕ → ℕ := fees 28860 8361 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29272 29276 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209303109125 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209303109125 from fiveReceiptSum% 209303109125)

private theorem medium : middleWord rowFee=35989105100 := fiveReceiptSum% 35989105100

private theorem headCost : receiptPart 0 5161 headTerm=162232530297 := fiveMomentPart% 5161, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row384-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28860 rowFee≤531671663000 := by
  have middleCost : middleBudget words 512 28860 952≤6663350763 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28860 952≤117483567715 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28860) (d:=952) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28860) (d:=952) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28860) (a:=5161) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5161+j=7409+j+952 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5161+512+j=7921+j+952 by omega])
  have bound : (centeredDebit 28860 rowFee:ℝ)≤531671663000 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5929 stageAt ceilingAt) 0 6697=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5929 stageAt ceilingAt), 6697

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5929
    stageAt ceilingAt 0 6697=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5929
    0 6697 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29272 29276 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=384) (j:=238) (start:=8361) (headCount:=6697) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29272 29276 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29272 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=384) (marks:=531671663000) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row384

namespace Row385

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row385-head.bin" 6701
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 10053505, 956
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 956=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6701=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=956) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28864

private def rowFee : ℕ → ℕ := fees 28864 8365 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29276 29280 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209305112091 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209305112091 from fiveReceiptSum% 209305112091)

private theorem medium : middleWord rowFee=35989507353 := fiveReceiptSum% 35989507353

private theorem headCost : receiptPart 0 5165 headTerm=162286080606 := fiveMomentPart% 5165, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row385-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28864 rowFee≤531675043082 := by
  have middleCost : middleBudget words 512 28864 956≤6659333933 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28864 956≤117435009099 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28864) (d:=956) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28864) (d:=956) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28864) (a:=5165) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5165+j=7409+j+956 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5165+512+j=7921+j+956 by omega])
  have bound : (centeredDebit 28864 rowFee:ℝ)≤531675043082 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5925 stageAt ceilingAt) 0 6701=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5925 stageAt ceilingAt), 6701

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5925
    stageAt ceilingAt 0 6701=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5925
    0 6701 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29276 29280 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=385) (j:=239) (start:=8365) (headCount:=6701) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29276 29280 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29276 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=385) (marks:=531675043082) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row385

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
