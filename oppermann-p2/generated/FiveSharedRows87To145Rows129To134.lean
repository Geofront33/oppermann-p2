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

namespace Row129

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row129-head.bin" 6785
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3217776, 6785
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27648

private def rowFee : ℕ → ℕ := fees 27648 8449 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28048 28064 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208669519592 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208669519592 from fiveReceiptSum% 208669519592)

private theorem medium : middleWord rowFee=35861861841 := fiveReceiptSum% 35861861841

private theorem headCost : receiptPart 0 5249 headTerm=163559204031 := fiveMomentPart% 5249, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row129-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27648 rowFee≤530731120066 := by
  have middleCost : middleBudget words 1536 27648 672≤19297736963 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27648 2064≤103342797639 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27648) (d:=672) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27648) (d:=2064) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27648) (a:=5249) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5249+j=7777+j+672 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5249+1536+j=7921+j+2064 by omega])
  have bound : (centeredDebit 27648 rowFee:ℝ)≤530731120066 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6785=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7153 stageAt ceilingAt 0 6785=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7153, stageAt, ceilingAt, 6785

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7153
    stageAt ceilingAt 0 6785=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7153
    stageAt ceilingAt 0 6785).symm.trans cached

private theorem checked : checkRowThrough 28048 28064 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=129) (j:=42) (start:=8449) (headCount:=6785) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28048 28064 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28048 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=129) (marks:=530731120066) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row129

namespace Row130

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row130-head.bin" 6801
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3243760, 6801
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27664

private def rowFee : ℕ → ℕ := fees 27664 8465 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28064 28080 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208678245414 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208678245414 from fiveReceiptSum% 208678245414)

private theorem medium : middleWord rowFee=35863614242 := fiveReceiptSum% 35863614242

private theorem headCost : receiptPart 0 5265 headTerm=163775441843 := fiveMomentPart% 5265, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row130-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27664 rowFee≤530745848739 := by
  have middleCost : middleBudget words 1536 27664 688≤19252992502 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27664 2080≤103175554738 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27664) (d:=688) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27664) (d:=2080) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27664) (a:=5265) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5265+j=7777+j+688 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5265+1536+j=7921+j+2080 by omega])
  have bound : (centeredDebit 27664 rowFee:ℝ)≤530745848739 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6801=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7137 stageAt ceilingAt 0 6801=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7137, stageAt, ceilingAt, 6801

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7137
    stageAt ceilingAt 0 6801=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7137
    stageAt ceilingAt 0 6801).symm.trans cached

private theorem checked : checkRowThrough 28064 28080 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=130) (j:=43) (start:=8465) (headCount:=6801) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28064 28080 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28064 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=130) (marks:=530745848739) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row130

namespace Row131

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row131-head.bin" 6817
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3269760, 6817
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27680

private def rowFee : ℕ → ℕ := fees 27680 8481 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28080 28096 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208686961140 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208686961140 from fiveReceiptSum% 208686961140)

private theorem medium : middleWord rowFee=35865364609 := fiveReceiptSum% 35865364609

private theorem headCost : receiptPart 0 5281 headTerm=163991071514 := fiveMomentPart% 5281, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row131-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27680 rowFee≤530760559498 := by
  have middleCost : middleBudget words 1536 27680 704≤19208416724 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27680 2096≤103008745511 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27680) (d:=704) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27680) (d:=2096) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27680) (a:=5281) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5281+j=7777+j+704 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5281+1536+j=7921+j+2096 by omega])
  have bound : (centeredDebit 27680 rowFee:ℝ)≤530760559498 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6817=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7121 stageAt ceilingAt 0 6817=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7121, stageAt, ceilingAt, 6817

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7121
    stageAt ceilingAt 0 6817=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7121
    stageAt ceilingAt 0 6817).symm.trans cached

private theorem checked : checkRowThrough 28080 28096 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=131) (j:=44) (start:=8481) (headCount:=6817) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28080 28096 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28080 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=131) (marks:=530760559498) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row131

namespace Row132

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row132-head.bin" 6833
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3295776, 6833
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27696

private def rowFee : ℕ → ℕ := fees 27696 8497 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28096 28112 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208695666827 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208695666827 from fiveReceiptSum% 208695666827)

private theorem medium : middleWord rowFee=35867112954 := fiveReceiptSum% 35867112954

private theorem headCost : receiptPart 0 5297 headTerm=164206095436 := fiveMomentPart% 5297, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row132-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27696 rowFee≤530775252310 := by
  have middleCost : middleBudget words 1536 27696 720≤19164008726 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27696 2112≤102842368367 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27696) (d:=720) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27696) (d:=2112) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27696) (a:=5297) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5297+j=7777+j+720 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5297+1536+j=7921+j+2112 by omega])
  have bound : (centeredDebit 27696 rowFee:ℝ)≤530775252310 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6833=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7105 stageAt ceilingAt 0 6833=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7105, stageAt, ceilingAt, 6833

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7105
    stageAt ceilingAt 0 6833=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7105
    stageAt ceilingAt 0 6833).symm.trans cached

private theorem checked : checkRowThrough 28096 28112 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=132) (j:=45) (start:=8497) (headCount:=6833) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28096 28112 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28096 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=132) (marks:=530775252310) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row132

namespace Row133

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row133-head.bin" 6849
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3321808, 6849
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27712

private def rowFee : ℕ → ℕ := fees 27712 8513 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28112 28128 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208704362433 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208704362433 from fiveReceiptSum% 208704362433)

private theorem medium : middleWord rowFee=35868859293 := fiveReceiptSum% 35868859293

private theorem headCost : receiptPart 0 5313 headTerm=164420516250 := fiveMomentPart% 5313, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row133-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27712 rowFee≤530789927306 := by
  have middleCost : middleBudget words 1536 27712 736≤19119767611 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27712 2128≤102676421719 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27712) (d:=736) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27712) (d:=2128) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27712) (a:=5313) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5313+j=7777+j+736 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5313+1536+j=7921+j+2128 by omega])
  have bound : (centeredDebit 27712 rowFee:ℝ)≤530789927306 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6849=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7089 stageAt ceilingAt 0 6849=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7089, stageAt, ceilingAt, 6849

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7089
    stageAt ceilingAt 0 6849=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7089
    stageAt ceilingAt 0 6849).symm.trans cached

private theorem checked : checkRowThrough 28112 28128 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=133) (j:=46) (start:=8513) (headCount:=6849) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28112 28128 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28112 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=133) (marks:=530789927306) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row133

namespace Row134

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row134-head.bin" 6865
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3347856, 6865
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27728

private def rowFee : ℕ → ℕ := fees 27728 8529 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28128 28144 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208713048002 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208713048002 from fiveReceiptSum% 208713048002)

private theorem medium : middleWord rowFee=35870603608 := fiveReceiptSum% 35870603608

private theorem headCost : receiptPart 0 5329 headTerm=164634336421 := fiveMomentPart% 5329, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row134-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27728 rowFee≤530804584510 := by
  have middleCost : middleBudget words 1536 27728 752≤19075692487 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27728 2144≤102510903992 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27728) (d:=752) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27728) (d:=2144) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27728) (a:=5329) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5329+j=7777+j+752 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5329+1536+j=7921+j+2144 by omega])
  have bound : (centeredDebit 27728 rowFee:ℝ)≤530804584510 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6865=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7073 stageAt ceilingAt 0 6865=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7073, stageAt, ceilingAt, 6865

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7073
    stageAt ceilingAt 0 6865=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7073
    stageAt ceilingAt 0 6865).symm.trans cached

private theorem checked : checkRowThrough 28128 28144 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=134) (j:=47) (start:=8529) (headCount:=6865) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28128 28144 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28128 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=134) (marks:=530804584510) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row134

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
