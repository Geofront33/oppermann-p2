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

namespace Row296

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row296-head.bin" 6345
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7648725, 600
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 600=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6345=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=600) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28508

private def rowFee : ℕ → ℕ := fees 28508 8009 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28920 28924 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209124647443 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209124647443 from fiveReceiptSum% 209124647443)

private theorem medium : middleWord rowFee=35953264727 := fiveReceiptSum% 35953264727

private theorem headCost : receiptPart 0 4809 headTerm=157369240494 := fiveMomentPart% 4809, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row296-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28508 rowFee≤531370143393 := by
  have middleCost : middleBudget words 512 28508 600≤7033130585 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28508 600≤121889860144 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28508) (d:=600) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28508) (d:=600) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28508) (a:=4809) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4809+j=7409+j+600 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4809+512+j=7921+j+600 by omega])
  have bound : (centeredDebit 28508 rowFee:ℝ)≤531370143393 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6281 stageAt ceilingAt) 0 6345=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6281 stageAt ceilingAt), 6345

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6281
    stageAt ceilingAt 0 6345=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6281
    0 6345 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28920 28924 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=296) (j:=150) (start:=8009) (headCount:=6345) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28920 28924 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28920 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=296) (marks:=531370143393) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row296

namespace Row297

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row297-head.bin" 6349
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7675569, 604
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 604=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6349=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=604) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28512

private def rowFee : ℕ → ℕ := fees 28512 8013 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28924 28928 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209126700165 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209126700165 from fiveReceiptSum% 209126700165)

private theorem medium : middleWord rowFee=35953676978 := fiveReceiptSum% 35953676978

private theorem headCost : receiptPart 0 4813 headTerm=157426231560 := fiveMomentPart% 4813, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row297-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28512 rowFee≤531373613409 := by
  have middleCost : middleBudget words 512 28512 604≤7028739629 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28512 604≤121838265077 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28512) (d:=604) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28512) (d:=604) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28512) (a:=4813) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4813+j=7409+j+604 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4813+512+j=7921+j+604 by omega])
  have bound : (centeredDebit 28512 rowFee:ℝ)≤531373613409 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6277 stageAt ceilingAt) 0 6349=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6277 stageAt ceilingAt), 6349

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6277
    stageAt ceilingAt 0 6349=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6277
    0 6349 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28924 28928 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=297) (j:=151) (start:=8013) (headCount:=6349) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28924 28928 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28924 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=297) (marks:=531373613409) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row297

namespace Row298

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row298-head.bin" 6353
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7702417, 608
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 608=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6353=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=608) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28516

private def rowFee : ℕ → ℕ := fees 28516 8017 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28928 28932 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209128752302 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209128752302 from fiveReceiptSum% 209128752302)

private theorem medium : middleWord rowFee=35954089114 := fiveReceiptSum% 35954089114

private theorem headCost : receiptPart 0 4817 headTerm=157483184282 := fiveMomentPart% 4817, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row298-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28516 rowFee≤531377084968 := by
  have middleCost : middleBudget words 512 28516 608≤7024353200 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28516 608≤121786706070 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28516) (d:=608) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28516) (d:=608) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28516) (a:=4817) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4817+j=7409+j+608 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4817+512+j=7921+j+608 by omega])
  have bound : (centeredDebit 28516 rowFee:ℝ)≤531377084968 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6273 stageAt ceilingAt) 0 6353=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6273 stageAt ceilingAt), 6353

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6273
    stageAt ceilingAt 0 6353=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6273
    0 6353 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28928 28932 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=298) (j:=152) (start:=8017) (headCount:=6353) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28928 28932 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28928 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=298) (marks:=531377084968) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row298

namespace Row299

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row299-head.bin" 6357
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7729269, 612
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 612=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6357=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=612) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28520

private def rowFee : ℕ → ℕ := fees 28520 8021 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28932 28936 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209130803884 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209130803884 from fiveReceiptSum% 209130803884)

private theorem medium : middleWord rowFee=35954501128 := fiveReceiptSum% 35954501128

private theorem headCost : receiptPart 0 4821 headTerm=157540097913 := fiveMomentPart% 4821, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row299-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28520 rowFee≤531380557300 := by
  have middleCost : middleBudget words 512 28520 612≤7019971291 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28520 612≤121735183084 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28520) (d:=612) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28520) (d:=612) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28520) (a:=4821) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4821+j=7409+j+612 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4821+512+j=7921+j+612 by omega])
  have bound : (centeredDebit 28520 rowFee:ℝ)≤531380557300 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6269 stageAt ceilingAt) 0 6357=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6269 stageAt ceilingAt), 6357

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6269
    stageAt ceilingAt 0 6357=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6269
    0 6357 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28932 28936 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=299) (j:=153) (start:=8021) (headCount:=6357) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28932 28936 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28932 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=299) (marks:=531380557300) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row299

namespace Row300

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row300-head.bin" 6361
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7756125, 616
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 616=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6361=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=616) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28524

private def rowFee : ℕ → ℕ := fees 28524 8025 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28936 28940 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209132854898 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209132854898 from fiveReceiptSum% 209132854898)

private theorem medium : middleWord rowFee=35954913030 := fiveReceiptSum% 35954913030

private theorem headCost : receiptPart 0 4825 headTerm=157596963690 := fiveMomentPart% 4825, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row300-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28524 rowFee≤531384021596 := by
  have middleCost : middleBudget words 512 28524 616≤7015593896 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28524 616≤121683696082 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28524) (d:=616) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28524) (d:=616) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28524) (a:=4825) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4825+j=7409+j+616 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4825+512+j=7921+j+616 by omega])
  have bound : (centeredDebit 28524 rowFee:ℝ)≤531384021596 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6265 stageAt ceilingAt) 0 6361=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6265 stageAt ceilingAt), 6361

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6265
    stageAt ceilingAt 0 6361=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6265
    0 6361 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28936 28940 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=300) (j:=154) (start:=8025) (headCount:=6361) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28936 28940 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28936 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=300) (marks:=531384021596) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row300

namespace Row301

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row301-head.bin" 6365
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7782985, 620
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 620=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6365=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=620) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28528

private def rowFee : ℕ → ℕ := fees 28528 8029 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28940 28944 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209134905299 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209134905299 from fiveReceiptSum% 209134905299)

private theorem medium : middleWord rowFee=35955324816 := fiveReceiptSum% 35955324816

private theorem headCost : receiptPart 0 4829 headTerm=157653791243 := fiveMomentPart% 4829, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row301-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28528 rowFee≤531387487394 := by
  have middleCost : middleBudget words 512 28528 620≤7011221008 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28528 620≤121632245028 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28528) (d:=620) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28528) (d:=620) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28528) (a:=4829) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4829+j=7409+j+620 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4829+512+j=7921+j+620 by omega])
  have bound : (centeredDebit 28528 rowFee:ℝ)≤531387487394 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6261 stageAt ceilingAt) 0 6365=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6261 stageAt ceilingAt), 6365

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6261
    stageAt ceilingAt 0 6365=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6261
    0 6365 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28940 28944 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=301) (j:=155) (start:=8029) (headCount:=6365) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28940 28944 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28940 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=301) (marks:=531387487394) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row301

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
