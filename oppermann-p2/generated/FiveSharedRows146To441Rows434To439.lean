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

namespace Row434

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row434-head.bin" 6897
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11391009, 1152
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1152=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6897=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1152) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29060

private def rowFee : ℕ → ℕ := fees 29060 8561 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29472 29476 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209402581740 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209402581740 from fiveReceiptSum% 209402581740)

private theorem medium : middleWord rowFee=36009082137 := fiveReceiptSum% 36009082137

private theorem headCost : receiptPart 0 5361 headTerm=164865147451 := fiveMomentPart% 5361, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row434-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29060 rowFee≤531839496104 := by
  have middleCost : middleBudget words 512 29060 1152≤6467282444 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29060 1152≤115095402332 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29060) (d:=1152) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29060) (d:=1152) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29060) (a:=5361) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5361+j=7409+j+1152 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5361+512+j=7921+j+1152 by omega])
  have bound : (centeredDebit 29060 rowFee:ℝ)≤531839496104 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5729 stageAt ceilingAt) 0 6897=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5729 stageAt ceilingAt), 6897

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5729
    stageAt ceilingAt 0 6897=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5729
    0 6897 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29472 29476 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=434) (j:=288) (start:=8561) (headCount:=6897) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29472 29476 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29472 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=434) (marks:=531839496104) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row434

namespace Row435

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row435-head.bin" 6901
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11418405, 1156
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1156=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6901=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1156) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29064

private def rowFee : ℕ → ℕ := fees 29064 8565 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29476 29480 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209404557233 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209404557233 from fiveReceiptSum% 209404557233)

private theorem medium : middleWord rowFee=36009478872 := fiveReceiptSum% 36009478872

private theorem headCost : receiptPart 0 5365 headTerm=164916883096 := fiveMomentPart% 5365, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row435-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29064 rowFee≤531842830608 := by
  have middleCost : middleBudget words 512 29064 1156≤6463458140 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29064 1156≤115048453267 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29064) (d:=1156) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29064) (d:=1156) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29064) (a:=5365) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5365+j=7409+j+1156 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5365+512+j=7921+j+1156 by omega])
  have bound : (centeredDebit 29064 rowFee:ℝ)≤531842830608 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5725 stageAt ceilingAt) 0 6901=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5725 stageAt ceilingAt), 6901

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5725
    stageAt ceilingAt 0 6901=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5725
    0 6901 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29476 29480 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=435) (j:=289) (start:=8565) (headCount:=6901) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29476 29480 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29476 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=435) (marks:=531842830608) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row435

namespace Row436

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row436-head.bin" 6905
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11445805, 1160
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1160=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6905=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1160) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29068

private def rowFee : ℕ → ℕ := fees 29068 8569 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29480 29484 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209406532168 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209406532168 from fiveReceiptSum% 209406532168)

private theorem medium : middleWord rowFee=36009875506 := fiveReceiptSum% 36009875506

private theorem headCost : receiptPart 0 5369 headTerm=164968576692 := fiveMomentPart% 5369, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row436-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29068 rowFee≤531846157507 := by
  have middleCost : middleBudget words 512 29068 1160≤6459637551 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29068 1160≤115001535590 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29068) (d:=1160) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29068) (d:=1160) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29068) (a:=5369) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5369+j=7409+j+1160 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5369+512+j=7921+j+1160 by omega])
  have bound : (centeredDebit 29068 rowFee:ℝ)≤531846157507 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5721 stageAt ceilingAt) 0 6905=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5721 stageAt ceilingAt), 6905

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5721
    stageAt ceilingAt 0 6905=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5721
    0 6905 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29480 29484 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=436) (j:=290) (start:=8569) (headCount:=6905) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29480 29484 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29480 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=436) (marks:=531846157507) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row436

namespace Row437

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row437-head.bin" 6909
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11473209, 1164
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1164=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6909=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1164) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29072

private def rowFee : ℕ → ℕ := fees 29072 8573 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29484 29488 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209408506583 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209408506583 from fiveReceiptSum% 209408506583)

private theorem medium : middleWord rowFee=36010272021 := fiveReceiptSum% 36010272021

private theorem headCost : receiptPart 0 5373 headTerm=165020237297 := fiveMomentPart% 5373, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row437-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29072 rowFee≤531849485844 := by
  have middleCost : middleBudget words 512 29072 1164≤6455820672 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29072 1164≤114954649271 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29072) (d:=1164) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29072) (d:=1164) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29072) (a:=5373) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5373+j=7409+j+1164 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5373+512+j=7921+j+1164 by omega])
  have bound : (centeredDebit 29072 rowFee:ℝ)≤531849485844 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5717 stageAt ceilingAt) 0 6909=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5717 stageAt ceilingAt), 6909

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5717
    stageAt ceilingAt 0 6909=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5717
    0 6909 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29484 29488 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=437) (j:=291) (start:=8573) (headCount:=6909) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29484 29488 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29484 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=437) (marks:=531849485844) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row437

namespace Row438

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row438-head.bin" 6913
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11500617, 1168
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1168=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6913=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1168) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29076

private def rowFee : ℕ → ℕ := fees 29076 8577 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29488 29492 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209410480433 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209410480433 from fiveReceiptSum% 209410480433)

private theorem medium : middleWord rowFee=36010668432 := fiveReceiptSum% 36010668432

private theorem headCost : receiptPart 0 5377 headTerm=165071865045 := fiveMomentPart% 5377, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row438-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29076 rowFee≤531852815687 := by
  have middleCost : middleBudget words 512 29076 1168≤6452007497 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29076 1168≤114907794280 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29076) (d:=1168) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29076) (d:=1168) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29076) (a:=5377) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5377+j=7409+j+1168 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5377+512+j=7921+j+1168 by omega])
  have bound : (centeredDebit 29076 rowFee:ℝ)≤531852815687 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5713 stageAt ceilingAt) 0 6913=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5713 stageAt ceilingAt), 6913

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5713
    stageAt ceilingAt 0 6913=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5713
    0 6913 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29488 29492 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=438) (j:=292) (start:=8577) (headCount:=6913) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29488 29492 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29488 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=438) (marks:=531852815687) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row438

namespace Row439

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row439-head.bin" 6917
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 11528029, 1172
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 1172=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6917=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=1172) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*29080

private def rowFee : ℕ → ℕ := fees 29080 8581 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29492 29496 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209412453761 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209412453761 from fiveReceiptSum% 209412453761)

private theorem medium : middleWord rowFee=36011064728 := fiveReceiptSum% 36011064728

private theorem headCost : receiptPart 0 5381 headTerm=165123459194 := fiveMomentPart% 5381, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row439-head-chunks.txt", 0

private theorem debitBound : centeredDebit 29080 rowFee≤531856146291 := by
  have middleCost : middleBudget words 512 29080 1172≤6448198022 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 29080 1172≤114860970586 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=29080) (d:=1172) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=29080) (d:=1172) (by decide) (by decide)).trans tailCost
  have result := debit (h:=29080) (a:=5381) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5381+j=7409+j+1172 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5381+512+j=7921+j+1172 by omega])
  have bound : (centeredDebit 29080 rowFee:ℝ)≤531856146291 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5709 stageAt ceilingAt) 0 6917=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5709 stageAt ceilingAt), 6917

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5709
    stageAt ceilingAt 0 6917=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5709
    0 6917 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29492 29496 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=439) (j:=293) (start:=8581) (headCount:=6917) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29492 29496 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29492 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=439) (marks:=531856146291) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row439

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
