import FiveSharedRows51To54Data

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

namespace FiveSharedRows51To54
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row51

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row51-head.bin" 2977
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1240320, 2977
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26400

private def rowFee : ℕ → ℕ := fees 26400 4641 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26800 26816 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207956317890 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207956317890 from fiveReceiptSum% 207956317890)

private theorem medium : middleWord rowFee=35718631459 := fiveReceiptSum% 35718631459
private theorem headCost : receiptPart 0 1441 headTerm=80674584319 := fiveMomentPart% 1441, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row51-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26400 rowFee≤529529652992 := by
  have middleCost : middleBudget words 4096 26400 0≤87309905701 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26400 816≤117870213623 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26400) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26400) (d:=816) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26400) (a:=1441) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1441+j=4641+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1441+4096+j=7921+j+816 by omega])
  have bound : (centeredDebit 26400 rowFee:ℝ)≤529529652992 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2977=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8401 stageAt ceilingAt 0 2977=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8401, stageAt, ceilingAt, 2977

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8401
    stageAt ceilingAt 0 2977=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8401
    stageAt ceilingAt 0 2977).symm.trans cached

private theorem checked : checkRowThrough 26800 26816 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=51) (j:=0) (start:=4641) (headCount:=2977) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26800 26816 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26800 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=51) (marks:=529529652992) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row51

namespace Row52

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row52-head.bin" 2993
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1265056, 2993
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26416

private def rowFee : ℕ → ℕ := fees 26416 4657 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26816 26832 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207965887935 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207965887935 from fiveReceiptSum% 207965887935)

private theorem medium : middleWord rowFee=35720553371 := fiveReceiptSum% 35720553371
private theorem headCost : receiptPart 0 1457 headTerm=81290920920 := fiveMomentPart% 1457, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row52-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26416 rowFee≤529670421968 := by
  have middleCost : middleBudget words 4096 26416 16≤87029602437 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26416 832≤117663457305 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26416) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26416) (d:=832) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26416) (a:=1457) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1457+j=4641+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1457+4096+j=7921+j+832 by omega])
  have bound : (centeredDebit 26416 rowFee:ℝ)≤529670421968 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 2993=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8385 stageAt ceilingAt 0 2993=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8385, stageAt, ceilingAt, 2993

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8385
    stageAt ceilingAt 0 2993=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8385
    stageAt ceilingAt 0 2993).symm.trans cached

private theorem checked : checkRowThrough 26816 26832 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=52) (j:=1) (start:=4657) (headCount:=2993) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26816 26832 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26816 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=52) (marks:=529670421968) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row52

namespace Row53

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row53-head.bin" 3009
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1289808, 3009
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26432

private def rowFee : ℕ → ℕ := fees 26432 4673 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26832 26848 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207975446406 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207975446406 from fiveReceiptSum% 207975446406)

private theorem medium : middleWord rowFee=35722472959 := fiveReceiptSum% 35722472959
private theorem headCost : receiptPart 0 1473 headTerm=81903097459 := fiveMomentPart% 1473, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row53-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26432 rowFee≤529809164686 := by
  have middleCost : middleBudget words 4096 26432 32≤86750858615 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26432 848≤117457289247 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26432) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26432) (d:=848) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26432) (a:=1473) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1473+j=4641+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1473+4096+j=7921+j+848 by omega])
  have bound : (centeredDebit 26432 rowFee:ℝ)≤529809164686 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3009=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8369 stageAt ceilingAt 0 3009=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8369, stageAt, ceilingAt, 3009

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8369
    stageAt ceilingAt 0 3009=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8369
    stageAt ceilingAt 0 3009).symm.trans cached

private theorem checked : checkRowThrough 26832 26848 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=53) (j:=2) (start:=4673) (headCount:=3009) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26832 26848 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26832 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=53) (marks:=529809164686) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row53

namespace Row54

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row54-head.bin" 3025
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1314576, 3025
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26448

private def rowFee : ℕ → ℕ := fees 26448 4689 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26848 26864 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207984993289 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207984993289 from fiveReceiptSum% 207984993289)

private theorem medium : middleWord rowFee=35724390217 := fiveReceiptSum% 35724390217
private theorem headCost : receiptPart 0 1489 headTerm=82511142909 := fiveMomentPart% 1489, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows51To54-receipts/row54-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26448 rowFee≤529945894763 := by
  have middleCost : middleBudget words 4096 26448 48≤86473661323 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26448 864≤117251707025 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26448) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26448) (d:=864) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26448) (a:=1489) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1489+j=4641+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1489+4096+j=7921+j+864 by omega])
  have bound : (centeredDebit 26448 rowFee:ℝ)≤529945894763 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3025=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8353 stageAt ceilingAt 0 3025=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8353, stageAt, ceilingAt, 3025

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8353
    stageAt ceilingAt 0 3025=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8353
    stageAt ceilingAt 0 3025).symm.trans cached

private theorem checked : checkRowThrough 26848 26864 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=54) (j:=3) (start:=4689) (headCount:=3025) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26848 26864 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26848 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=54) (marks:=529945894763) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row54

end FiveSharedRows51To54

/- Middle receipt SHA-256 d31798d575cd5938db8a6545a54e5a194093b52efa678ff16ae319eea8c3c9b0
   Head receipt SHA-256 ea3825af59e9d95228ca1851be92befa1f9d1027e8f9c2d8259b7ab5d48d1694 -/
