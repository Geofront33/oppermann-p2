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

namespace Row254

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row254-head.bin" 6177
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6524889, 432
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 432=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6177=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=432) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28340

private def rowFee : ℕ → ℕ := fees 28340 7841 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28752 28756 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209037909690 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209037909690 from fiveReceiptSum% 209037909690)

private theorem medium : middleWord rowFee=35935845247 := fiveReceiptSum% 35935845247

private theorem headCost : receiptPart 0 4641 headTerm=154938014537 := fiveMomentPart% 4641, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row254-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28340 rowFee≤531223412953 := by
  have middleCost : middleBudget words 512 28340 432≤7221729090 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28340 432≤124089914389 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28340) (d:=432) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28340) (d:=432) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28340) (a:=4641) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4641+j=7409+j+432 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4641+512+j=7921+j+432 by omega])
  have bound : (centeredDebit 28340 rowFee:ℝ)≤531223412953 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6449 stageAt ceilingAt) 0 6177=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6449 stageAt ceilingAt), 6177

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6449
    stageAt ceilingAt 0 6177=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6449
    0 6177 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28752 28756 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=254) (j:=108) (start:=7841) (headCount:=6177) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28752 28756 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28752 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=254) (marks:=531223412953) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row254

namespace Row255

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row255-head.bin" 6181
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6551565, 436
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 436=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6181=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=436) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28344

private def rowFee : ℕ → ℕ := fees 28344 7845 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28756 28760 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209039986805 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209039986805 from fiveReceiptSum% 209039986805)

private theorem medium : middleWord rowFee=35936262398 := fiveReceiptSum% 35936262398

private theorem headCost : receiptPart 0 4645 headTerm=154996769816 := fiveMomentPart% 4645, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row255-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28344 rowFee≤531226931378 := by
  have middleCost : middleBudget words 512 28344 436≤7217141788 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28344 436≤124036770571 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28344) (d:=436) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28344) (d:=436) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28344) (a:=4645) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4645+j=7409+j+436 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4645+512+j=7921+j+436 by omega])
  have bound : (centeredDebit 28344 rowFee:ℝ)≤531226931378 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6445 stageAt ceilingAt) 0 6181=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6445 stageAt ceilingAt), 6181

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6445
    stageAt ceilingAt 0 6181=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6445
    0 6181 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28756 28760 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=255) (j:=109) (start:=7845) (headCount:=6181) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28756 28760 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28756 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=255) (marks:=531226931378) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row255

namespace Row256

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row256-head.bin" 6185
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6578245, 440
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 440=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6185=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=440) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28348

private def rowFee : ℕ → ℕ := fees 28348 7849 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28760 28764 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209042063372 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209042063372 from fiveReceiptSum% 209042063372)

private theorem medium : middleWord rowFee=35936679433 := fiveReceiptSum% 35936679433

private theorem headCost : receiptPart 0 4649 headTerm=155055475285 := fiveMomentPart% 4649, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row256-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28348 rowFee≤531230441817 := by
  have middleCost : middleBudget words 512 28348 440≤7212559305 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28348 440≤123983664422 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28348) (d:=440) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28348) (d:=440) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28348) (a:=4649) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4649+j=7409+j+440 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4649+512+j=7921+j+440 by omega])
  have bound : (centeredDebit 28348 rowFee:ℝ)≤531230441817 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6441 stageAt ceilingAt) 0 6185=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6441 stageAt ceilingAt), 6185

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6441
    stageAt ceilingAt 0 6185=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6441
    0 6185 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28760 28764 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=256) (j:=110) (start:=7849) (headCount:=6185) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28760 28764 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28760 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=256) (marks:=531230441817) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row256

namespace Row257

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row257-head.bin" 6189
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6604929, 444
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 444=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6189=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=444) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28352

private def rowFee : ℕ → ℕ := fees 28352 7853 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28764 28768 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209044139338 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209044139338 from fiveReceiptSum% 209044139338)

private theorem medium : middleWord rowFee=35937096345 := fiveReceiptSum% 35937096345

private theorem headCost : receiptPart 0 4653 headTerm=155114140479 := fiveMomentPart% 4653, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row257-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28352 rowFee≤531233953700 := by
  have middleCost : middleBudget words 512 28352 444≤7207981635 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28352 444≤123930595903 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28352) (d:=444) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28352) (d:=444) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28352) (a:=4653) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4653+j=7409+j+444 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4653+512+j=7921+j+444 by omega])
  have bound : (centeredDebit 28352 rowFee:ℝ)≤531233953700 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6437 stageAt ceilingAt) 0 6189=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6437 stageAt ceilingAt), 6189

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6437
    stageAt ceilingAt 0 6189=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6437
    0 6189 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28764 28768 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=257) (j:=111) (start:=7853) (headCount:=6189) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28764 28768 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28764 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=257) (marks:=531233953700) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row257

namespace Row258

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row258-head.bin" 6193
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6631617, 448
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 448=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6193=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=448) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28356

private def rowFee : ℕ → ℕ := fees 28356 7857 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28768 28772 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209046214703 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209046214703 from fiveReceiptSum% 209046214703)

private theorem medium : middleWord rowFee=35937513142 := fiveReceiptSum% 35937513142

private theorem headCost : receiptPart 0 4657 headTerm=155172765641 := fiveMomentPart% 4657, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row258-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28356 rowFee≤531237467230 := by
  have middleCost : middleBudget words 512 28356 448≤7203408771 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28356 448≤123877564973 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28356) (d:=448) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28356) (d:=448) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28356) (a:=4657) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4657+j=7409+j+448 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4657+512+j=7921+j+448 by omega])
  have bound : (centeredDebit 28356 rowFee:ℝ)≤531237467230 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6433 stageAt ceilingAt) 0 6193=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6433 stageAt ceilingAt), 6193

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6433
    stageAt ceilingAt 0 6193=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6433
    0 6193 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28768 28772 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=258) (j:=112) (start:=7857) (headCount:=6193) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28768 28772 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28768 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=258) (marks:=531237467230) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row258

namespace Row259

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row259-head.bin" 6197
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6658309, 452
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 452=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6197=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=452) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28360

private def rowFee : ℕ → ℕ := fees 28360 7861 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28772 28776 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209048289507 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209048289507 from fiveReceiptSum% 209048289507)

private theorem medium : middleWord rowFee=35937929821 := fiveReceiptSum% 35937929821

private theorem headCost : receiptPart 0 4661 headTerm=155231349851 := fiveMomentPart% 4661, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row259-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28360 rowFee≤531240981479 := by
  have middleCost : middleBudget words 512 28360 452≤7198840705 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28360 452≤123824571595 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28360) (d:=452) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28360) (d:=452) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28360) (a:=4661) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4661+j=7409+j+452 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4661+512+j=7921+j+452 by omega])
  have bound : (centeredDebit 28360 rowFee:ℝ)≤531240981479 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6429 stageAt ceilingAt) 0 6197=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6429 stageAt ceilingAt), 6197

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6429
    stageAt ceilingAt 0 6197=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6429
    0 6197 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28772 28776 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=259) (j:=113) (start:=7861) (headCount:=6197) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28772 28776 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28772 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=259) (marks:=531240981479) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row259

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
