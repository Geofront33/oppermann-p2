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

namespace Row123

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row123-head.bin" 6689
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3062208, 6689
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27552

private def rowFee : ℕ → ℕ := fees 27552 8353 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27952 27968 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208616951778 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208616951778 from fiveReceiptSum% 208616951778)

private theorem medium : middleWord rowFee=35851304725 := fiveReceiptSum% 35851304725

private theorem headCost : receiptPart 0 5153 headTerm=162248862922 := fiveMomentPart% 5153, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row123-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27552 rowFee≤530642369493 := by
  have middleCost : middleBudget words 1536 27552 576≤19569797501 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27552 1968≤104355452567 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27552) (d:=576) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27552) (d:=1968) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27552) (a:=5153) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5153+j=7777+j+576 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5153+1536+j=7921+j+1968 by omega])
  have bound : (centeredDebit 27552 rowFee:ℝ)≤530642369493 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6689=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7249 stageAt ceilingAt 0 6689=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7249, stageAt, ceilingAt, 6689

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7249
    stageAt ceilingAt 0 6689=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7249
    stageAt ceilingAt 0 6689).symm.trans cached

private theorem checked : checkRowThrough 27952 27968 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=123) (j:=36) (start:=8353) (headCount:=6689) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27952 27968 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27952 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=123) (marks:=530642369493) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row123

namespace Row124

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row124-head.bin" 6705
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3088096, 6705
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27568

private def rowFee : ℕ → ℕ := fees 27568 8369 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27968 27984 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208625738479 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208625738479 from fiveReceiptSum% 208625738479)

private theorem medium : middleWord rowFee=35853069349 := fiveReceiptSum% 35853069349

private theorem headCost : receiptPart 0 5169 headTerm=162468803385 := fiveMomentPart% 5169, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row124-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27568 rowFee≤530657206475 := by
  have middleCost : middleBudget words 1536 27568 592≤19524021600 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27568 1984≤104185573662 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27568) (d:=592) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27568) (d:=1984) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27568) (a:=5169) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5169+j=7777+j+592 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5169+1536+j=7921+j+1984 by omega])
  have bound : (centeredDebit 27568 rowFee:ℝ)≤530657206475 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6705=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7233 stageAt ceilingAt 0 6705=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7233, stageAt, ceilingAt, 6705

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7233
    stageAt ceilingAt 0 6705=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7233
    stageAt ceilingAt 0 6705).symm.trans cached

private theorem checked : checkRowThrough 27968 27984 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=124) (j:=37) (start:=8369) (headCount:=6705) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27968 27984 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27968 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=124) (marks:=530657206475) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row124

namespace Row125

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row125-head.bin" 6721
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3114000, 6721
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27584

private def rowFee : ℕ → ℕ := fees 27584 8385 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 27984 28000 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208634515037 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208634515037 from fiveReceiptSum% 208634515037)

private theorem medium : middleWord rowFee=35854831931 := fiveReceiptSum% 35854831931

private theorem headCost : receiptPart 0 5185 headTerm=162688120338 := fiveMomentPart% 5185, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row125-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27584 rowFee≤530672025423 := by
  have middleCost : middleBudget words 1536 27584 608≤19478419941 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27584 2000≤104016138176 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27584) (d:=608) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27584) (d:=2000) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27584) (a:=5185) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5185+j=7777+j+608 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5185+1536+j=7921+j+2000 by omega])
  have bound : (centeredDebit 27584 rowFee:ℝ)≤530672025423 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6721=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7217 stageAt ceilingAt 0 6721=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7217, stageAt, ceilingAt, 6721

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7217
    stageAt ceilingAt 0 6721=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7217
    stageAt ceilingAt 0 6721).symm.trans cached

private theorem checked : checkRowThrough 27984 28000 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=125) (j:=38) (start:=8385) (headCount:=6721) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 27984 28000 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 27984 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=125) (marks:=530672025423) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row125

namespace Row126

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row126-head.bin" 6737
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3139920, 6737
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27600

private def rowFee : ℕ → ℕ := fees 27600 8401 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28000 28016 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208643281393 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208643281393 from fiveReceiptSum% 208643281393)

private theorem medium : middleWord rowFee=35856592467 := fiveReceiptSum% 35856592467

private theorem headCost : receiptPart 0 5201 headTerm=162906816239 := fiveMomentPart% 5201, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row126-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27600 rowFee≤530686826142 := by
  have middleCost : middleBudget words 1536 27600 624≤19432991580 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27600 2016≤103847144463 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27600) (d:=624) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27600) (d:=2016) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27600) (a:=5201) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5201+j=7777+j+624 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5201+1536+j=7921+j+2016 by omega])
  have bound : (centeredDebit 27600 rowFee:ℝ)≤530686826142 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6737=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7201 stageAt ceilingAt 0 6737=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7201, stageAt, ceilingAt, 6737

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7201
    stageAt ceilingAt 0 6737=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7201
    stageAt ceilingAt 0 6737).symm.trans cached

private theorem checked : checkRowThrough 28000 28016 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=126) (j:=39) (start:=8401) (headCount:=6737) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28000 28016 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28000 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=126) (marks:=530686826142) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row126

namespace Row127

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row127-head.bin" 6753
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3165856, 6753
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27616

private def rowFee : ℕ → ℕ := fees 27616 8417 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28016 28032 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208652037582 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208652037582 from fiveReceiptSum% 208652037582)

private theorem medium : middleWord rowFee=35858350957 := fiveReceiptSum% 35858350957

private theorem headCost : receiptPart 0 5217 headTerm=163124893796 := fiveMomentPart% 5217, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row127-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27616 rowFee≤530701608805 := by
  have middleCost : middleBudget words 1536 27616 640≤19387735583 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27616 2032≤103678590887 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27616) (d:=640) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27616) (d:=2032) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27616) (a:=5217) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5217+j=7777+j+640 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5217+1536+j=7921+j+2032 by omega])
  have bound : (centeredDebit 27616 rowFee:ℝ)≤530701608805 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6753=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7185 stageAt ceilingAt 0 6753=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7185, stageAt, ceilingAt, 6753

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7185
    stageAt ceilingAt 0 6753=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7185
    stageAt ceilingAt 0 6753).symm.trans cached

private theorem checked : checkRowThrough 28016 28032 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=127) (j:=40) (start:=8417) (headCount:=6753) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28016 28032 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28016 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=127) (marks:=530701608805) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row127

namespace Row128

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row128-head.bin" 6769
private def tape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 3191808, 6769
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*27632

private def rowFee : ℕ → ℕ := fees 27632 8433 1536 head.fee bandCeiling SharedTailWide.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28032 28048 13938 headStage envelope.stage wide.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208660783625 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208660783625 from fiveReceiptSum% 208660783625)

private theorem medium : middleWord rowFee=35860107419 := fiveReceiptSum% 35860107419

private theorem headCost : receiptPart 0 5233 headTerm=163342355499 := fiveMomentPart% 5233, headTerm, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/row128-head-chunks.txt", 0

private theorem debitBound : centeredDebit 27632 rowFee≤530716373380 := by
  have middleCost : middleBudget words 1536 27632 656≤19342651018 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailWide.words 17663 27632 2048≤103510475819 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=27632) (d:=656) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailWide.fee_budget (h:=27632) (d:=2048) (by decide) (by decide)).trans tailCost
  have result := debit (h:=27632) (a:=5233) (b:=1536) (c:=17663) head.fee bandCeiling SharedTailWide.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5233+j=7777+j+656 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5233+1536+j=7921+j+2048 by omega])
  have bound : (centeredDebit 27632 rowFee:ℝ)≤530716373380 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6769=true := fiveReceiptTrue%

private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16
    7169 stageAt ceilingAt 0 6769=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 7169, stageAt, ceilingAt, 6769

private theorem headLimits : sharedLimitCheck LimitArchive.bank 16 7169
    stageAt ceilingAt 0 6769=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 7169
    stageAt ceilingAt 0 6769).symm.trans cached

private theorem checked : checkRowThrough 28032 28048 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=128) (j:=41) (start:=8433) (headCount:=6769) (midCount:=1536)
    head headStage bandCeiling SharedTailWide.ceiling (by decide) (by decide) (by decide) envelope wide
    (by decide) (by decide) rfl middleRead wide_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28032 28048 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28032 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=128) (marks:=530716373380) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row128

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca
   Head receipt SHA-256 523b4737e733678ab765f9acf3f5f014fc330fe5cb4922a3b2815967b31eaa5d -/
