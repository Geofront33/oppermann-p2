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

namespace Row87

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row87-head.bin" 6113
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2140896, 6113
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26976

private def rowFee : ℕ → ℕ := fees 26976 7777 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27376 27392 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208293687847 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208293687847 from fiveReceiptSum% 208293687847)

private theorem medium : middleWord rowFee=35786384285 := fiveReceiptSum% 35786384285

private theorem headCost : receiptPart 0 4577 headTerm=153892383127 := fiveMomentPart% 4577, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row87-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26976 rowFee≤530095816752 := by
  have middleCost : middleBudget words 1536 26976 0≤21342322036 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26976 1392≤110781039457 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26976) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26976) (d:=1392) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26976) (a:=4577) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4577+j=7777+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4577+1536+j=7921+j+1392 by omega])
  have bound : (centeredDebit 26976 rowFee:ℝ)≤530095816752 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6113=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7825 stageAt ceilingAt 0 6113=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7825, stageAt, ceilingAt, 6113

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7825
    stageAt ceilingAt 0 6113=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7825
    stageAt ceilingAt 0 6113).symm.trans cached

private theorem checked : checkRowThrough 27376 27392 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=87) (j:=0) (start:=7777) (headCount:=6113) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27376 27392 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27376 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=87) (marks:=530095816752) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row87

namespace Row88

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row88-head.bin" 6129
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2166208, 6129
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26992

private def rowFee : ℕ → ℕ := fees 26992 7793 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27392 27408 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208302853707 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208302853707 from fiveReceiptSum% 208302853707)

private theorem medium : middleWord rowFee=35788225048 := fiveReceiptSum% 35788225048

private theorem headCost : receiptPart 0 4593 headTerm=154136646020 := fiveMomentPart% 4593, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row88-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26992 rowFee≤530111332610 := by
  have middleCost : middleBudget words 1536 26992 16≤21289583654 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26992 1408≤110594024181 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26992) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26992) (d:=1408) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26992) (a:=4593) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4593+j=7777+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4593+1536+j=7921+j+1408 by omega])
  have bound : (centeredDebit 26992 rowFee:ℝ)≤530111332610 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6129=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7809 stageAt ceilingAt 0 6129=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7809, stageAt, ceilingAt, 6129

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7809
    stageAt ceilingAt 0 6129=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7809
    stageAt ceilingAt 0 6129).symm.trans cached

private theorem checked : checkRowThrough 27392 27408 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=88) (j:=1) (start:=7793) (headCount:=6129) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27392 27408 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27392 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=88) (marks:=530111332610) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row88

namespace Row89

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row89-head.bin" 6145
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2191536, 6145
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27008

private def rowFee : ℕ → ℕ := fees 27008 7809 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27408 27424 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208312008689 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208312008689 from fiveReceiptSum% 208312008689)

private theorem medium : middleWord rowFee=35790063616 := fiveReceiptSum% 35790063616

private theorem headCost : receiptPart 0 4609 headTerm=154380180474 := fiveMomentPart% 4609, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row89-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27008 rowFee≤530126829019 := by
  have middleCost : middleBudget words 1536 27008 32≤21237058474 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27008 1424≤110407517766 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27008) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27008) (d:=1424) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27008) (a:=4609) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4609+j=7777+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4609+1536+j=7921+j+1424 by omega])
  have bound : (centeredDebit 27008 rowFee:ℝ)≤530126829019 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6145=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7793 stageAt ceilingAt 0 6145=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7793, stageAt, ceilingAt, 6145

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7793
    stageAt ceilingAt 0 6145=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7793
    stageAt ceilingAt 0 6145).symm.trans cached

private theorem checked : checkRowThrough 27408 27424 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=89) (j:=2) (start:=7809) (headCount:=6145) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27408 27424 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27408 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=89) (marks:=530126829019) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row89

namespace Row90

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row90-head.bin" 6161
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2216880, 6161
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27024

private def rowFee : ℕ → ℕ := fees 27024 7825 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27424 27440 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208321152836 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208321152836 from fiveReceiptSum% 208321152836)

private theorem medium : middleWord rowFee=35791900015 := fiveReceiptSum% 35791900015

private theorem headCost : receiptPart 0 4625 headTerm=154622989633 := fiveMomentPart% 4625, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row90-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27024 rowFee≤530142305970 := by
  have middleCost : middleBudget words 1536 27024 48≤21184745266 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27024 1440≤110221518220 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27024) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27024) (d:=1440) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27024) (a:=4625) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4625+j=7777+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4625+1536+j=7921+j+1440 by omega])
  have bound : (centeredDebit 27024 rowFee:ℝ)≤530142305970 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6161=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7777 stageAt ceilingAt 0 6161=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7777, stageAt, ceilingAt, 6161

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7777
    stageAt ceilingAt 0 6161=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7777
    stageAt ceilingAt 0 6161).symm.trans cached

private theorem checked : checkRowThrough 27424 27440 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=90) (j:=3) (start:=7825) (headCount:=6161) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27424 27440 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27424 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=90) (marks:=530142305970) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row90

namespace Row91

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row91-head.bin" 6177
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2242240, 6177
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27040

private def rowFee : ℕ → ℕ := fees 27040 7841 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27440 27456 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208330286153 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208330286153 from fiveReceiptSum% 208330286153)

private theorem medium : middleWord rowFee=35793734232 := fiveReceiptSum% 35793734232

private theorem headCost : receiptPart 0 4641 headTerm=154865076742 := fiveMomentPart% 4641, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row91-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27040 rowFee≤530157763499 := by
  have middleCost : middleBudget words 1536 27040 64≤21132642810 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27040 1456≤110036023562 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27040) (d:=64) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27040) (d:=1456) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27040) (a:=4641) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4641+j=7777+j+64 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4641+1536+j=7921+j+1456 by omega])
  have bound : (centeredDebit 27040 rowFee:ℝ)≤530157763499 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6177=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7761 stageAt ceilingAt 0 6177=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7761, stageAt, ceilingAt, 6177

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7761
    stageAt ceilingAt 0 6177=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7761
    stageAt ceilingAt 0 6177).symm.trans cached

private theorem checked : checkRowThrough 27440 27456 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=91) (j:=4) (start:=7841) (headCount:=6177) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27440 27456 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27440 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=91) (marks:=530157763499) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row91

namespace Row92

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row92-head.bin" 6193
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2267616, 6193
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27056

private def rowFee : ℕ → ℕ := fees 27056 7857 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27456 27472 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208339408705 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208339408705 from fiveReceiptSum% 208339408705)

private theorem medium : middleWord rowFee=35795566288 := fiveReceiptSum% 35795566288

private theorem headCost : receiptPart 0 4657 headTerm=155106445024 := fiveMomentPart% 4657, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row92-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27056 rowFee≤530173201734 := by
  have middleCost : middleBudget words 1536 27056 80≤21080749896 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27056 1472≤109851031821 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27056) (d:=80) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27056) (d:=1472) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27056) (a:=4657) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4657+j=7777+j+80 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4657+1536+j=7921+j+1472 by omega])
  have bound : (centeredDebit 27056 rowFee:ℝ)≤530173201734 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6193=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7745 stageAt ceilingAt 0 6193=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7745, stageAt, ceilingAt, 6193

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7745
    stageAt ceilingAt 0 6193=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7745
    stageAt ceilingAt 0 6193).symm.trans cached

private theorem checked : checkRowThrough 27456 27472 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=92) (j:=5) (start:=7857) (headCount:=6193) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27456 27472 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27456 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=92) (marks:=530173201734) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row92

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
