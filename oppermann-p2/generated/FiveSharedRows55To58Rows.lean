import FiveSharedRows55To58Data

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

namespace FiveSharedRows55To58
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row55

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row55-head.bin" 3041
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1339360, 3041
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26464

private def rowFee : ℕ → ℕ := fees 26464 4705 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26864 26880 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=207994528666 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=207994528666 from fiveReceiptSum% 207994528666)

private theorem medium : middleWord rowFee=35726305167 := fiveReceiptSum% 35726305167
private theorem headCost : receiptPart 0 1505 headTerm=83114947280 := fiveMomentPart% 1505, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row55-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26464 rowFee≤529594302709 := by
  have middleCost : middleBudget words 4096 26464 0≤85711813369 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26464 880≤117046708227 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26464) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26464) (d:=880) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26464) (a:=1505) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1505+j=4705+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1505+4096+j=7921+j+880 by omega])
  have bound : (centeredDebit 26464 rowFee:ℝ)≤529594302709 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3041=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8337 stageAt ceilingAt 0 3041=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8337, stageAt, ceilingAt, 3041

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8337
    stageAt ceilingAt 0 3041=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8337
    stageAt ceilingAt 0 3041).symm.trans cached

private theorem checked : checkRowThrough 26864 26880 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=55) (j:=0) (start:=4705) (headCount:=3041) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26864 26880 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26864 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=55) (marks:=529594302709) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row55

namespace Row56

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row56-head.bin" 3057
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1364160, 3057
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26480

private def rowFee : ℕ → ℕ := fees 26480 4721 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26880 26896 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208004052482 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208004052482 from fiveReceiptSum% 208004052482)

private theorem medium : middleWord rowFee=35728217801 := fiveReceiptSum% 35728217801
private theorem headCost : receiptPart 0 1521 headTerm=83714844999 := fiveMomentPart% 1521, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row56-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26480 rowFee≤529728777646 := by
  have middleCost : middleBudget words 4096 26480 16≤85439371909 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26480 896≤116842290455 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26480) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26480) (d:=896) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26480) (a:=1521) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1521+j=4705+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1521+4096+j=7921+j+896 by omega])
  have bound : (centeredDebit 26480 rowFee:ℝ)≤529728777646 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3057=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8321 stageAt ceilingAt 0 3057=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8321, stageAt, ceilingAt, 3057

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8321
    stageAt ceilingAt 0 3057=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8321
    stageAt ceilingAt 0 3057).symm.trans cached

private theorem checked : checkRowThrough 26880 26896 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=56) (j:=1) (start:=4721) (headCount:=3057) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26880 26896 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26880 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=56) (marks:=529728777646) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row56

namespace Row57

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row57-head.bin" 3073
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1388976, 3073
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26496

private def rowFee : ℕ → ℕ := fees 26496 4737 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26896 26912 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208013564842 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208013564842 from fiveReceiptSum% 208013564842)

private theorem medium : middleWord rowFee=35730128117 := fiveReceiptSum% 35730128117
private theorem headCost : receiptPart 0 1537 headTerm=84310753180 := fiveMomentPart% 1537, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row57-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26496 rowFee≤529861326288 := by
  have middleCost : middleBudget words 4096 26496 32≤85168428825 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26496 912≤116638451324 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26496) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26496) (d:=912) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26496) (a:=1537) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1537+j=4705+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1537+4096+j=7921+j+912 by omega])
  have bound : (centeredDebit 26496 rowFee:ℝ)≤529861326288 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3073=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8305 stageAt ceilingAt 0 3073=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8305, stageAt, ceilingAt, 3073

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8305
    stageAt ceilingAt 0 3073=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8305
    stageAt ceilingAt 0 3073).symm.trans cached

private theorem checked : checkRowThrough 26896 26912 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=57) (j:=2) (start:=4737) (headCount:=3073) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26896 26912 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26896 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=57) (marks:=529861326288) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row57

namespace Row58

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row58-head.bin" 3089
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1413808, 3089
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26512

private def rowFee : ℕ → ℕ := fees 26512 4753 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26912 26928 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208023065680 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208023065680 from fiveReceiptSum% 208023065680)

private theorem medium : middleWord rowFee=35732036140 := fiveReceiptSum% 35732036140
private theorem headCost : receiptPart 0 1553 headTerm=84902699001 := fiveMomentPart% 1553, headTerm, "generated-inputs/oppermann-five-batches47-62/FiveSharedRows55To58-receipts/row58-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26512 rowFee≤529991961147 := by
  have middleCost : middleBudget words 4096 26512 48≤84898971863 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26512 928≤116435188463 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26512) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26512) (d:=928) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26512) (a:=1553) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1553+j=4705+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1553+4096+j=7921+j+928 by omega])
  have bound : (centeredDebit 26512 rowFee:ℝ)≤529991961147 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3089=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8289 stageAt ceilingAt 0 3089=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8289, stageAt, ceilingAt, 3089

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8289
    stageAt ceilingAt 0 3089=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8289
    stageAt ceilingAt 0 3089).symm.trans cached

private theorem checked : checkRowThrough 26912 26928 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=58) (j:=3) (start:=4753) (headCount:=3089) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26912 26928 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26912 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=58) (marks:=529991961147) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row58

end FiveSharedRows55To58

/- Middle receipt SHA-256 7c3611614fcda9cbab2c0236e1e4b4d373f10cede7afb65c347a5cae6734cfc3
   Head receipt SHA-256 680104c305c25754bd7deab96877335df61895ec2b61c53c44426dcc980266a3 -/
