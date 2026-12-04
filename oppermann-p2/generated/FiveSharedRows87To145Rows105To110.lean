import FiveSharedRows87To145Data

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

namespace FiveSharedRows87To145
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row105

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row105-head.bin" 6401
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2598960, 6401
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27264

private def rowFee : ℕ → ℕ := fees 27264 8065 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27664 27680 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208457027193 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208457027193 from fiveReceiptSum% 208457027193)

private theorem medium : middleWord rowFee=35819187352 := fiveReceiptSum% 35819187352

private theorem headCost : receiptPart 0 4865 headTerm=158180234249 := fiveMomentPart% 4865, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row105-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27264 rowFee≤530372151329 := by
  have middleCost : middleBudget words 1536 27264 288≤20424675673 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27264 1680≤107491026862 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27264) (d:=288) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27264) (d:=1680) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27264) (a:=4865) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4865+j=7777+j+288 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4865+1536+j=7921+j+1680 by omega])
  have bound : (centeredDebit 27264 rowFee:ℝ)≤530372151329 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6401=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7537 stageAt ceilingAt 0 6401=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7537, stageAt, ceilingAt, 6401

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7537
    stageAt ceilingAt 0 6401=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7537
    stageAt ceilingAt 0 6401).symm.trans cached

private theorem checked : checkRowThrough 27664 27680 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=105) (j:=18) (start:=8065) (headCount:=6401) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27664 27680 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27664 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=105) (marks:=530372151329) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row105

namespace Row106

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row106-head.bin" 6417
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2624560, 6417
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27280

private def rowFee : ℕ → ℕ := fees 27280 8081 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27680 27696 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208466000459 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208466000459 from fiveReceiptSum% 208466000459)

private theorem medium : middleWord rowFee=35820989438 := fiveReceiptSum% 35820989438

private theorem headCost : receiptPart 0 4881 headTerm=158411863084 := fiveMomentPart% 4881, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row106-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27280 rowFee≤530387321968 := by
  have middleCost : middleBudget words 1536 27280 304≤20375594178 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27280 1696≤107312874809 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27280) (d:=304) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27280) (d:=1696) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27280) (a:=4881) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4881+j=7777+j+304 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4881+1536+j=7921+j+1696 by omega])
  have bound : (centeredDebit 27280 rowFee:ℝ)≤530387321968 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6417=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7521 stageAt ceilingAt 0 6417=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7521, stageAt, ceilingAt, 6417

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7521
    stageAt ceilingAt 0 6417=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7521
    stageAt ceilingAt 0 6417).symm.trans cached

private theorem checked : checkRowThrough 27680 27696 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=106) (j:=19) (start:=8081) (headCount:=6417) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27680 27696 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27680 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=106) (marks:=530387321968) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row106

namespace Row107

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row107-head.bin" 6433
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2650176, 6433
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27296

private def rowFee : ℕ → ℕ := fees 27296 8097 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27696 27712 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208474963237 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208474963237 from fiveReceiptSum% 208474963237)

private theorem medium : middleWord rowFee=35822789412 := fiveReceiptSum% 35822789412

private theorem headCost : receiptPart 0 4897 headTerm=158642818690 := fiveMomentPart% 4897, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row107-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27296 rowFee≤530402473790 := by
  have middleCost : middleBudget words 1536 27296 320≤20326705113 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27296 1712≤107135197338 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27296) (d:=320) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27296) (d:=1712) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27296) (a:=4897) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4897+j=7777+j+320 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4897+1536+j=7921+j+1712 by omega])
  have bound : (centeredDebit 27296 rowFee:ℝ)≤530402473790 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6433=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7505 stageAt ceilingAt 0 6433=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7505, stageAt, ceilingAt, 6433

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7505
    stageAt ceilingAt 0 6433=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7505
    stageAt ceilingAt 0 6433).symm.trans cached

private theorem checked : checkRowThrough 27696 27712 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=107) (j:=20) (start:=8097) (headCount:=6433) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27696 27712 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27696 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=107) (marks:=530402473790) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row107

namespace Row108

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row108-head.bin" 6449
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2675808, 6449
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27312

private def rowFee : ℕ → ℕ := fees 27312 8113 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27712 27728 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208483915519 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208483915519 from fiveReceiptSum% 208483915519)

private theorem medium : middleWord rowFee=35824587285 := fiveReceiptSum% 35824587285

private theorem headCost : receiptPart 0 4913 headTerm=158873104027 := fiveMomentPart% 4913, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row108-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27312 rowFee≤530417606874 := by
  have middleCost : middleBudget words 1536 27312 336≤20278007405 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27312 1728≤106957992638 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27312) (d:=336) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27312) (d:=1728) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27312) (a:=4913) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4913+j=7777+j+336 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4913+1536+j=7921+j+1728 by omega])
  have bound : (centeredDebit 27312 rowFee:ℝ)≤530417606874 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6449=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7489 stageAt ceilingAt 0 6449=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7489, stageAt, ceilingAt, 6449

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7489
    stageAt ceilingAt 0 6449=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7489
    stageAt ceilingAt 0 6449).symm.trans cached

private theorem checked : checkRowThrough 27712 27728 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=108) (j:=21) (start:=8113) (headCount:=6449) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27712 27728 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27712 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=108) (marks:=530417606874) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row108

namespace Row109

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row109-head.bin" 6465
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2701456, 6465
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27328

private def rowFee : ℕ → ℕ := fees 27328 8129 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27728 27744 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208492857281 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208492857281 from fiveReceiptSum% 208492857281)

private theorem medium : middleWord rowFee=35826383044 := fiveReceiptSum% 35826383044

private theorem headCost : receiptPart 0 4929 headTerm=159102721822 := fiveMomentPart% 4929, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row109-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27328 rowFee≤530432721042 := by
  have middleCost : middleBudget words 1536 27328 352≤20229499986 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27328 1744≤106781258909 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27328) (d:=352) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27328) (d:=1744) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27328) (a:=4929) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4929+j=7777+j+352 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4929+1536+j=7921+j+1744 by omega])
  have bound : (centeredDebit 27328 rowFee:ℝ)≤530432721042 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6465=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7473 stageAt ceilingAt 0 6465=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7473, stageAt, ceilingAt, 6465

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7473
    stageAt ceilingAt 0 6465=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7473
    stageAt ceilingAt 0 6465).symm.trans cached

private theorem checked : checkRowThrough 27728 27744 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=109) (j:=22) (start:=8129) (headCount:=6465) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27728 27744 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27728 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=109) (marks:=530432721042) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row109

namespace Row110

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row110-head.bin" 6481
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2727120, 6481
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27344

private def rowFee : ℕ → ℕ := fees 27344 8145 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27744 27760 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208501788586 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208501788586 from fiveReceiptSum% 208501788586)

private theorem medium : middleWord rowFee=35828176694 := fiveReceiptSum% 35828176694

private theorem headCost : receiptPart 0 4945 headTerm=159331675065 := fiveMomentPart% 4945, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row110-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27344 rowFee≤530447816504 := by
  have middleCost : middleBudget words 1536 27344 368≤20181181799 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27344 1760≤106604994360 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27344) (d:=368) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27344) (d:=1760) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27344) (a:=4945) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4945+j=7777+j+368 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4945+1536+j=7921+j+1760 by omega])
  have bound : (centeredDebit 27344 rowFee:ℝ)≤530447816504 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6481=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7457 stageAt ceilingAt 0 6481=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7457, stageAt, ceilingAt, 6481

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7457
    stageAt ceilingAt 0 6481=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7457
    stageAt ceilingAt 0 6481).symm.trans cached

private theorem checked : checkRowThrough 27744 27760 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=110) (j:=23) (start:=8145) (headCount:=6481) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27744 27760 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27744 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=110) (marks:=530447816504) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row110

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
