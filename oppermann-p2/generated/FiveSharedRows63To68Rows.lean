import FiveSharedRows63To68Data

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

namespace FiveSharedRows63To68
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords

namespace Row63

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row63-head.bin" 3169
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1538208, 3169
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26592

private def rowFee : ℕ → ℕ := fees 26592 4833 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 26992 27008 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208070398430 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208070398430 from fiveReceiptSum% 208070398430)

private theorem medium : middleWord rowFee=35741541786 := fiveReceiptSum% 35741541786
private theorem headCost : receiptPart 0 1633 headTerm=87804095128 := fiveMomentPart% 1633, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row63-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26592 rowFee≤529722640818 := by
  have middleCost : middleBudget words 4096 26592 0≤82679169347 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26592 1008≤115427436127 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26592) (d:=0) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26592) (d:=1008) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26592) (a:=1633) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1633+j=4833+j+0 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1633+4096+j=7921+j+1008 by omega])
  have bound : (centeredDebit 26592 rowFee:ℝ)≤529722640818 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3169=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8209 stageAt ceilingAt 0 3169=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8209, stageAt, ceilingAt, 3169

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8209
    stageAt ceilingAt 0 3169=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8209
    stageAt ceilingAt 0 3169).symm.trans cached

private theorem checked : checkRowThrough 26992 27008 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=63) (j:=0) (start:=4833) (headCount:=3169) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 26992 27008 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26992 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=63) (marks:=529722640818) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row63

namespace Row64

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row64-head.bin" 3185
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1563136, 3185
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26608

private def rowFee : ℕ → ℕ := fees 26608 4849 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27008 27024 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208079830847 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208079830847 from fiveReceiptSum% 208079830847)

private theorem medium : middleWord rowFee=35743436065 := fiveReceiptSum% 35743436065
private theorem headCost : receiptPart 0 1649 headTerm=88373090873 := fiveMomentPart% 1649, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row64-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26608 rowFee≤529845391455 := by
  have middleCost : middleBudget words 4096 26608 16≤82421451851 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26608 1024≤115227581819 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26608) (d:=16) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26608) (d:=1024) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26608) (a:=1649) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1649+j=4833+j+16 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1649+4096+j=7921+j+1024 by omega])
  have bound : (centeredDebit 26608 rowFee:ℝ)≤529845391455 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3185=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8193 stageAt ceilingAt 0 3185=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8193, stageAt, ceilingAt, 3185

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8193
    stageAt ceilingAt 0 3185=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8193
    stageAt ceilingAt 0 3185).symm.trans cached

private theorem checked : checkRowThrough 27008 27024 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=64) (j:=1) (start:=4849) (headCount:=3185) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27008 27024 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27008 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=64) (marks:=529845391455) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row64

namespace Row65

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row65-head.bin" 3201
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1588080, 3201
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26624

private def rowFee : ℕ → ℕ := fees 26624 4865 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27024 27040 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208089251909 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208089251909 from fiveReceiptSum% 208089251909)

private theorem medium : middleWord rowFee=35745328060 := fiveReceiptSum% 35745328060
private theorem headCost : receiptPart 0 1665 headTerm=88938411828 := fiveMomentPart% 1665, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row65-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26624 rowFee≤529966399550 := by
  have middleCost : middleBudget words 4096 26624 32≤82165120208 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26624 1040≤115028287545 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26624) (d:=32) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26624) (d:=1040) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26624) (a:=1665) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1665+j=4833+j+32 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1665+4096+j=7921+j+1040 by omega])
  have bound : (centeredDebit 26624 rowFee:ℝ)≤529966399550 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3201=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8177 stageAt ceilingAt 0 3201=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8177, stageAt, ceilingAt, 3201

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8177
    stageAt ceilingAt 0 3201=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8177
    stageAt ceilingAt 0 3201).symm.trans cached

private theorem checked : checkRowThrough 27024 27040 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=65) (j:=2) (start:=4865) (headCount:=3201) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27024 27040 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27024 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=65) (marks:=529966399550) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row65

namespace Row66

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row66-head.bin" 3217
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1613040, 3217
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26640

private def rowFee : ℕ → ℕ := fees 26640 4881 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27040 27056 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208098661669 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208098661669 from fiveReceiptSum% 208098661669)

private theorem medium : middleWord rowFee=35747217782 := fiveReceiptSum% 35747217782
private theorem headCost : receiptPart 0 1681 headTerm=89500080783 := fiveMomentPart% 1681, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row66-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26640 rowFee≤530085674629 := by
  have middleCost : middleBudget words 4096 26640 48≤81910163358 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26640 1056≤114829551037 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26640) (d:=48) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26640) (d:=1056) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26640) (a:=1681) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1681+j=4833+j+48 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1681+4096+j=7921+j+1056 by omega])
  have bound : (centeredDebit 26640 rowFee:ℝ)≤530085674629 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3217=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8161 stageAt ceilingAt 0 3217=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8161, stageAt, ceilingAt, 3217

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8161
    stageAt ceilingAt 0 3217=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8161
    stageAt ceilingAt 0 3217).symm.trans cached

private theorem checked : checkRowThrough 27040 27056 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=66) (j:=3) (start:=4881) (headCount:=3217) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27040 27056 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27040 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=66) (marks:=530085674629) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row66

namespace Row67

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row67-head.bin" 3233
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1638016, 3233
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26656

private def rowFee : ℕ → ℕ := fees 26656 4897 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27056 27072 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208108060090 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208108060090 from fiveReceiptSum% 208108060090)

private theorem medium : middleWord rowFee=35749105237 := fiveReceiptSum% 35749105237
private theorem headCost : receiptPart 0 1697 headTerm=90058135440 := fiveMomentPart% 1697, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row67-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26656 rowFee≤530203241165 := by
  have middleCost : middleBudget words 4096 26656 64≤81656570359 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26656 1072≤114631370039 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26656) (d:=64) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26656) (d:=1072) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26656) (a:=1697) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1697+j=4833+j+64 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1697+4096+j=7921+j+1072 by omega])
  have bound : (centeredDebit 26656 rowFee:ℝ)≤530203241165 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3233=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8145 stageAt ceilingAt 0 3233=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8145, stageAt, ceilingAt, 3233

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8145
    stageAt ceilingAt 0 3233=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8145
    stageAt ceilingAt 0 3233).symm.trans cached

private theorem checked : checkRowThrough 27056 27072 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=67) (j:=4) (start:=4897) (headCount:=3233) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27056 27072 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27056 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=67) (marks:=530203241165) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row67

namespace Row68

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row68-head.bin" 3249
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1663008, 3249
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*26672

private def rowFee : ℕ → ℕ := fees 26672 4913 4096 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27072 27088 11378 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208117447291 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208117447291 from fiveReceiptSum% 208117447291)

private theorem medium : middleWord rowFee=35750990429 := fiveReceiptSum% 35750990429
private theorem headCost : receiptPart 0 1713 headTerm=90612612077 := fiveMomentPart% 1713, headTerm, "generated-inputs/oppermann-five-batches63-86/FiveSharedRows63To68-receipts/row68-head-chunks.txt", 0

private theorem debitBound : centeredDebit 26672 rowFee≤530319122487 := by
  have middleCost : middleBudget words 4096 26672 80≤81404330384 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 26672 1088≤114433742306 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=26672) (d:=80) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=26672) (d:=1088) (by decide) (by decide)).trans tailCost
  have result := debit (h:=26672) (a:=1713) (b:=4096) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+1713+j=4833+j+80 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+1713+4096+j=7921+j+1088 by omega])
  have bound : (centeredDebit 26672 rowFee:ℝ)≤530319122487 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 3249=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    8129 stageAt ceilingAt 0 3249=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8129, stageAt, ceilingAt, 3249

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 8129
    stageAt ceilingAt 0 3249=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8129
    stageAt ceilingAt 0 3249).symm.trans cached

private theorem checked : checkRowThrough 27072 27088 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=68) (j:=5) (start:=4913) (headCount:=3249) (midCount:=4096)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27072 27088 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27072 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=68) (marks:=530319122487) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row68

end FiveSharedRows63To68

/- Middle receipt SHA-256 ee180cffde08bcd8dd2364e332cd5a64270f421dca057288661b4e5e9ae94a83
   Head receipt SHA-256 0dfe95a715145ff1c0a56e187d2bef7320d82f6a4c900033775563cfcea80866 -/
