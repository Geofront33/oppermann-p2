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

namespace Row141

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row141-head.bin" 6977
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3530640, 6977
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27840

private def rowFee : ℕ → ℕ := fees 27840 8641 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28240 28256 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208773567573 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208773567573 from fiveReceiptSum% 208773567573)

private theorem medium : middleWord rowFee=35882757673 := fiveReceiptSum% 35882757673

private theorem headCost : receiptPart 0 5441 headTerm=166114465745 := fiveMomentPart% 5441, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row141-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27840 rowFee≤530906690826 := by
  have middleCost : middleBudget words 1536 27840 864≤18771740842 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27840 2256≤101364158993 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27840) (d:=864) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27840) (d:=2256) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27840) (a:=5441) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5441+j=7777+j+864 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5441+1536+j=7921+j+2256 by omega])
  have bound : (centeredDebit 27840 rowFee:ℝ)≤530906690826 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6977=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6961 stageAt ceilingAt 0 6977=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6961, stageAt, ceilingAt, 6977

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6961
    stageAt ceilingAt 0 6977=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6961
    stageAt ceilingAt 0 6977).symm.trans cached

private theorem checked : checkRowThrough 28240 28256 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=141) (j:=54) (start:=8641) (headCount:=6977) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28240 28256 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28240 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=141) (marks:=530906690826) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row141

namespace Row142

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row142-head.bin" 6993
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3556816, 6993
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27856

private def rowFee : ℕ → ℕ := fees 27856 8657 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28256 28272 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208782173489 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208782173489 from fiveReceiptSum% 208782173489)

private theorem medium : middleWord rowFee=35884485982 := fiveReceiptSum% 35884485982

private theorem headCost : receiptPart 0 5457 headTerm=166323568697 := fiveMomentPart% 5457, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row142-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27856 rowFee≤530921207360 := by
  have middleCost : middleBudget words 1536 27856 880≤18728962314 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27856 2272≤101202016878 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27856) (d:=880) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27856) (d:=2272) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27856) (a:=5457) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5457+j=7777+j+880 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5457+1536+j=7921+j+2272 by omega])
  have bound : (centeredDebit 27856 rowFee:ℝ)≤530921207360 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6993=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6945 stageAt ceilingAt 0 6993=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6945, stageAt, ceilingAt, 6993

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6945
    stageAt ceilingAt 0 6993=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6945
    stageAt ceilingAt 0 6993).symm.trans cached

private theorem checked : checkRowThrough 28256 28272 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=142) (j:=55) (start:=8657) (headCount:=6993) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28256 28272 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28256 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=142) (marks:=530921207360) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row142

namespace Row143

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row143-head.bin" 7009
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3583008, 7009
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27872

private def rowFee : ℕ → ℕ := fees 27872 8673 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28272 28288 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208790769526 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208790769526 from fiveReceiptSum% 208790769526)

private theorem medium : middleWord rowFee=35886212323 := fiveReceiptSum% 35886212323

private theorem headCost : receiptPart 0 5473 headTerm=166532092858 := fiveMomentPart% 5473, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row143-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27872 rowFee≤530935706611 := by
  have middleCost : middleBudget words 1536 27872 896≤18686342034 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27872 2288≤101040289870 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27872) (d:=896) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27872) (d:=2288) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27872) (a:=5473) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5473+j=7777+j+896 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5473+1536+j=7921+j+2288 by omega])
  have bound : (centeredDebit 27872 rowFee:ℝ)≤530935706611 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 7009=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6929 stageAt ceilingAt 0 7009=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6929, stageAt, ceilingAt, 7009

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6929
    stageAt ceilingAt 0 7009=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6929
    stageAt ceilingAt 0 7009).symm.trans cached

private theorem checked : checkRowThrough 28272 28288 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=143) (j:=56) (start:=8673) (headCount:=7009) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28272 28288 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28272 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=143) (marks:=530935706611) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row143

namespace Row144

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row144-head.bin" 7025
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3609216, 7025
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27888

private def rowFee : ℕ → ℕ := fees 27888 8689 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28288 28304 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208799355699 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208799355699 from fiveReceiptSum% 208799355699)

private theorem medium : middleWord rowFee=35887936675 := fiveReceiptSum% 35887936675

private theorem headCost : receiptPart 0 5489 headTerm=166740040417 := fiveMomentPart% 5489, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row144-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27888 rowFee≤530950188439 := by
  have middleCost : middleBudget words 1536 27888 912≤18643879170 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27888 2304≤100878976478 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27888) (d:=912) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27888) (d:=2304) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27888) (a:=5489) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5489+j=7777+j+912 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5489+1536+j=7921+j+2304 by omega])
  have bound : (centeredDebit 27888 rowFee:ℝ)≤530950188439 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 7025=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6913 stageAt ceilingAt 0 7025=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6913, stageAt, ceilingAt, 7025

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6913
    stageAt ceilingAt 0 7025=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6913
    stageAt ceilingAt 0 7025).symm.trans cached

private theorem checked : checkRowThrough 28288 28304 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=144) (j:=57) (start:=8689) (headCount:=7025) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28288 28304 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28288 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=144) (marks:=530950188439) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row144

namespace Row145

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row145-head.bin" 7041
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3635440, 7041
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27904

private def rowFee : ℕ → ℕ := fees 27904 8705 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28304 28320 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208807932033 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208807932033 from fiveReceiptSum% 208807932033)

private theorem medium : middleWord rowFee=35889659052 := fiveReceiptSum% 35889659052

private theorem headCost : receiptPart 0 5505 headTerm=166947413856 := fiveMomentPart% 5505, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row145-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27904 rowFee≤530964653055 := by
  have middleCost : middleBudget words 1536 27904 928≤18601572897 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27904 2320≤100718075217 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27904) (d:=928) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27904) (d:=2320) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27904) (a:=5505) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5505+j=7777+j+928 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5505+1536+j=7921+j+2320 by omega])
  have bound : (centeredDebit 27904 rowFee:ℝ)≤530964653055 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 7041=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    6897 stageAt ceilingAt 0 7041=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 6897, stageAt, ceilingAt, 7041

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 6897
    stageAt ceilingAt 0 7041=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 6897
    stageAt ceilingAt 0 7041).symm.trans cached

private theorem checked : checkRowThrough 28304 28320 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=145) (j:=58) (start:=8705) (headCount:=7041) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28304 28320 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28304 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=145) (marks:=530964653055) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row145

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
