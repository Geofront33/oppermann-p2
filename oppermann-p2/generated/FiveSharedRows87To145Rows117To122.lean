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

namespace Row117

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row117-head.bin" 6593
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2907216, 6593
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27456

private def rowFee : ℕ → ℕ := fees 27456 8257 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27856 27872 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208564016354 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208564016354 from fiveReceiptSum% 208564016354)

private theorem medium : middleWord rowFee=35840673792 := fiveReceiptSum% 35840673792

private theorem headCost : receiptPart 0 5057 headTerm=160915976571 := fiveMomentPart% 5057, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row117-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27456 rowFee≤530552963419 := by
  have middleCost : middleBudget words 1536 27456 480≤19848165643 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27456 1872≤105384131059 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27456) (d:=480) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27456) (d:=1872) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27456) (a:=5057) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5057+j=7777+j+480 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5057+1536+j=7921+j+1872 by omega])
  have bound : (centeredDebit 27456 rowFee:ℝ)≤530552963419 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6593=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7345 stageAt ceilingAt 0 6593=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7345, stageAt, ceilingAt, 6593

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7345
    stageAt ceilingAt 0 6593=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7345
    stageAt ceilingAt 0 6593).symm.trans cached

private theorem checked : checkRowThrough 27856 27872 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=117) (j:=30) (start:=8257) (headCount:=6593) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27856 27872 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27856 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=117) (marks:=530552963419) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row117

namespace Row118

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row118-head.bin" 6609
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2933008, 6609
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27472

private def rowFee : ℕ → ℕ := fees 27472 8273 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27872 27888 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208572864620 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208572864620 from fiveReceiptSum% 208572864620)

private theorem medium : middleWord rowFee=35842450775 := fiveReceiptSum% 35842450775

private theorem headCost : receiptPart 0 5073 headTerm=161139714297 := fiveMomentPart% 5073, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row118-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27472 rowFee≤530567910388 := by
  have middleCost : middleBudget words 1536 27472 496≤19801324108 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27472 1888≤105211556588 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27472) (d:=496) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27472) (d:=1888) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27472) (a:=5073) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5073+j=7777+j+496 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5073+1536+j=7921+j+1888 by omega])
  have bound : (centeredDebit 27472 rowFee:ℝ)≤530567910388 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6609=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7329 stageAt ceilingAt 0 6609=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7329, stageAt, ceilingAt, 6609

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7329
    stageAt ceilingAt 0 6609=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7329
    stageAt ceilingAt 0 6609).symm.trans cached

private theorem checked : checkRowThrough 27872 27888 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=118) (j:=31) (start:=8273) (headCount:=6609) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27872 27888 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27872 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=118) (marks:=530567910388) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row118

namespace Row119

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row119-head.bin" 6625
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2958816, 6625
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27488

private def rowFee : ℕ → ℕ := fees 27488 8289 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27888 27904 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208581702562 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208581702562 from fiveReceiptSum% 208581702562)

private theorem medium : middleWord rowFee=35844225685 := fiveReceiptSum% 35844225685

private theorem headCost : receiptPart 0 5089 headTerm=161362812388 := fiveMomentPart% 5089, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row119-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27488 rowFee≤530582838848 := by
  have middleCost : middleBudget words 1536 27488 512≤19754662617 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27488 1904≤105039435596 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27488) (d:=512) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27488) (d:=1904) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27488) (a:=5089) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5089+j=7777+j+512 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5089+1536+j=7921+j+1904 by omega])
  have bound : (centeredDebit 27488 rowFee:ℝ)≤530582838848 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6625=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7313 stageAt ceilingAt 0 6625=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7313, stageAt, ceilingAt, 6625

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7313
    stageAt ceilingAt 0 6625=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7313
    stageAt ceilingAt 0 6625).symm.trans cached

private theorem checked : checkRowThrough 27888 27904 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=119) (j:=32) (start:=8289) (headCount:=6625) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27888 27904 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27888 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=119) (marks:=530582838848) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row119

namespace Row120

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row120-head.bin" 6641
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 2984640, 6641
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27504

private def rowFee : ℕ → ℕ := fees 27504 8305 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27904 27920 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208590530259 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208590530259 from fiveReceiptSum% 208590530259)

private theorem medium : middleWord rowFee=35845998535 := fiveReceiptSum% 35845998535

private theorem headCost : receiptPart 0 5105 headTerm=161585273584 := fiveMomentPart% 5105, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row120-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27504 rowFee≤530597748945 := by
  have middleCost : middleBudget words 1536 27504 528≤19708180184 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27504 1920≤104867766383 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27504) (d:=528) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27504) (d:=1920) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27504) (a:=5105) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5105+j=7777+j+528 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5105+1536+j=7921+j+1920 by omega])
  have bound : (centeredDebit 27504 rowFee:ℝ)≤530597748945 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6641=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7297 stageAt ceilingAt 0 6641=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7297, stageAt, ceilingAt, 6641

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7297
    stageAt ceilingAt 0 6641=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7297
    stageAt ceilingAt 0 6641).symm.trans cached

private theorem checked : checkRowThrough 27904 27920 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=120) (j:=33) (start:=8305) (headCount:=6641) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27904 27920 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27904 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=120) (marks:=530597748945) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row120

namespace Row121

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row121-head.bin" 6657
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3010480, 6657
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27520

private def rowFee : ℕ → ℕ := fees 27520 8321 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27920 27936 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208599347669 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208599347669 from fiveReceiptSum% 208599347669)

private theorem medium : middleWord rowFee=35847769321 := fiveReceiptSum% 35847769321

private theorem headCost : receiptPart 0 5121 headTerm=161807100632 := fiveMomentPart% 5121, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row121-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27520 rowFee≤530612640715 := by
  have middleCost : middleBudget words 1536 27520 544≤19661875833 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27520 1936≤104696547260 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27520) (d:=544) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27520) (d:=1936) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27520) (a:=5121) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5121+j=7777+j+544 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5121+1536+j=7921+j+1936 by omega])
  have bound : (centeredDebit 27520 rowFee:ℝ)≤530612640715 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6657=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7281 stageAt ceilingAt 0 6657=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7281, stageAt, ceilingAt, 6657

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7281
    stageAt ceilingAt 0 6657=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7281
    stageAt ceilingAt 0 6657).symm.trans cached

private theorem checked : checkRowThrough 27920 27936 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=121) (j:=34) (start:=8321) (headCount:=6657) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27920 27936 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27920 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=121) (marks:=530612640715) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row121

namespace Row122

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row122-head.bin" 6673
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3036336, 6673
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27536

private def rowFee : ℕ → ℕ := fees 27536 8337 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27936 27952 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208608154828 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208608154828 from fiveReceiptSum% 208608154828)

private theorem medium : middleWord rowFee=35849538053 := fiveReceiptSum% 35849538053

private theorem headCost : receiptPart 0 5137 headTerm=162028296132 := fiveMomentPart% 5137, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row122-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27536 rowFee≤530627514151 := by
  have middleCost : middleBudget words 1536 27536 560≤19615748593 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27536 1952≤104525776545 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27536) (d:=560) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27536) (d:=1952) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27536) (a:=5137) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5137+j=7777+j+560 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5137+1536+j=7921+j+1952 by omega])
  have bound : (centeredDebit 27536 rowFee:ℝ)≤530627514151 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6673=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7265 stageAt ceilingAt 0 6673=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7265, stageAt, ceilingAt, 6673

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7265
    stageAt ceilingAt 0 6673=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7265
    stageAt ceilingAt 0 6673).symm.trans cached

private theorem checked : checkRowThrough 27936 27952 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=122) (j:=35) (start:=8337) (headCount:=6673) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27936 27952 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27936 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=122) (marks:=530627514151) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row122

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
