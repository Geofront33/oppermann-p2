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

namespace Row284

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row284-head.bin" 6297
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7326909, 552
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 552=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6297=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=552) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28460

private def rowFee : ℕ → ℕ := fees 28460 7961 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28872 28876 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209099969712 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209099969712 from fiveReceiptSum% 209099969712)

private theorem medium : middleWord rowFee=35948308725 := fiveReceiptSum% 35948308725

private theorem headCost : receiptPart 0 4761 headTerm=156682125787 := fiveMomentPart% 4761, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row284-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28460 rowFee≤531328408969 := by
  have middleCost : middleBudget words 512 28460 552≤7086177607 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28460 552≤122511827138 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28460) (d:=552) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28460) (d:=552) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28460) (a:=4761) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4761+j=7409+j+552 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4761+512+j=7921+j+552 by omega])
  have bound : (centeredDebit 28460 rowFee:ℝ)≤531328408969 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6329 stageAt ceilingAt) 0 6297=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6329 stageAt ceilingAt), 6297

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6329
    stageAt ceilingAt 0 6297=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6329
    0 6297 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28872 28876 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=284) (j:=138) (start:=7961) (headCount:=6297) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28872 28876 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28872 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=284) (marks:=531328408969) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row284

namespace Row285

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row285-head.bin" 6301
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7353705, 556
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 556=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6301=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=556) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28464

private def rowFee : ℕ → ℕ := fees 28464 7965 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28876 28880 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209102029379 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209102029379 from fiveReceiptSum% 209102029379)

private theorem medium : middleWord rowFee=35948722358 := fiveReceiptSum% 35948722358

private theorem headCost : receiptPart 0 4765 headTerm=156739611497 := fiveMomentPart% 4765, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row285-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28464 rowFee≤531331891481 := by
  have middleCost : middleBudget words 512 28464 556≤7081731801 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28464 556≤122459796446 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28464) (d:=556) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28464) (d:=556) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28464) (a:=4765) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4765+j=7409+j+556 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4765+512+j=7921+j+556 by omega])
  have bound : (centeredDebit 28464 rowFee:ℝ)≤531331891481 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6325 stageAt ceilingAt) 0 6301=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6325 stageAt ceilingAt), 6301

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6325
    stageAt ceilingAt 0 6301=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6325
    0 6301 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28876 28880 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=285) (j:=139) (start:=7965) (headCount:=6301) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28876 28880 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28876 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=285) (marks:=531331891481) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row285

namespace Row286

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row286-head.bin" 6305
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7380505, 560
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 560=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6305=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=560) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28468

private def rowFee : ℕ → ℕ := fees 28468 7969 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28880 28884 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209104088458 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209104088458 from fiveReceiptSum% 209104088458)

private theorem medium : middleWord rowFee=35949135880 := fiveReceiptSum% 35949135880

private theorem headCost : receiptPart 0 4769 headTerm=156797058265 := fiveMomentPart% 4769, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row286-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28468 rowFee≤531335375471 := by
  have middleCost : middleBudget words 512 28468 560≤7077290604 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28468 560≤122407802264 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28468) (d:=560) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28468) (d:=560) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28468) (a:=4769) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4769+j=7409+j+560 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4769+512+j=7921+j+560 by omega])
  have bound : (centeredDebit 28468 rowFee:ℝ)≤531335375471 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6321 stageAt ceilingAt) 0 6305=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6321 stageAt ceilingAt), 6305

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6321
    stageAt ceilingAt 0 6305=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6321
    0 6305 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28880 28884 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=286) (j:=140) (start:=7969) (headCount:=6305) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28880 28884 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28880 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=286) (marks:=531335375471) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row286

namespace Row287

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row287-head.bin" 6309
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7407309, 564
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 564=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6309=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=564) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28472

private def rowFee : ℕ → ℕ := fees 28472 7973 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28884 28888 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209106146941 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209106146941 from fiveReceiptSum% 209106146941)

private theorem medium : middleWord rowFee=35949549287 := fiveReceiptSum% 35949549287

private theorem headCost : receiptPart 0 4773 headTerm=156854465479 := fiveMomentPart% 4773, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row287-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28472 rowFee≤531338860268 := by
  have middleCost : middleBudget words 512 28472 564≤7072854009 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28472 564≤122355844552 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28472) (d:=564) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28472) (d:=564) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28472) (a:=4773) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4773+j=7409+j+564 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4773+512+j=7921+j+564 by omega])
  have bound : (centeredDebit 28472 rowFee:ℝ)≤531338860268 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6317 stageAt ceilingAt) 0 6309=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6317 stageAt ceilingAt), 6309

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6317
    stageAt ceilingAt 0 6309=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6317
    0 6309 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28884 28888 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=287) (j:=141) (start:=7973) (headCount:=6309) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28884 28888 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28884 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=287) (marks:=531338860268) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row287

namespace Row288

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row288-head.bin" 6313
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7434117, 568
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 568=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6313=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=568) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28476

private def rowFee : ℕ → ℕ := fees 28476 7977 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28888 28892 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209108204866 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209108204866 from fiveReceiptSum% 209108204866)

private theorem medium : middleWord rowFee=35949962583 := fiveReceiptSum% 35949962583

private theorem headCost : receiptPart 0 4777 headTerm=156911824442 := fiveMomentPart% 4777, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row288-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28476 rowFee≤531342337173 := by
  have middleCost : middleBudget words 512 28476 568≤7068422008 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28476 568≤122303923274 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28476) (d:=568) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28476) (d:=568) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28476) (a:=4777) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4777+j=7409+j+568 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4777+512+j=7921+j+568 by omega])
  have bound : (centeredDebit 28476 rowFee:ℝ)≤531342337173 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6313 stageAt ceilingAt) 0 6313=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6313 stageAt ceilingAt), 6313

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6313
    stageAt ceilingAt 0 6313=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6313
    0 6313 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28888 28892 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=288) (j:=142) (start:=7977) (headCount:=6313) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28888 28892 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28888 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=288) (marks:=531342337173) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row288

namespace Row289

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row289-head.bin" 6317
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7460929, 572
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 572=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6317=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=572) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28480

private def rowFee : ℕ → ℕ := fees 28480 7981 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28892 28896 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209110262214 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209110262214 from fiveReceiptSum% 209110262214)

private theorem medium : middleWord rowFee=35950375758 := fiveReceiptSum% 35950375758

private theorem headCost : receiptPart 0 4781 headTerm=156969144498 := fiveMomentPart% 4781, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row289-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28480 rowFee≤531345815456 := by
  have middleCost : middleBudget words 512 28480 572≤7063994594 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28480 572≤122252038392 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28480) (d:=572) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28480) (d:=572) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28480) (a:=4781) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4781+j=7409+j+572 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4781+512+j=7921+j+572 by omega])
  have bound : (centeredDebit 28480 rowFee:ℝ)≤531345815456 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6309 stageAt ceilingAt) 0 6317=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6309 stageAt ceilingAt), 6317

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6309
    stageAt ceilingAt 0 6317=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6309
    0 6317 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28892 28896 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=289) (j:=143) (start:=7981) (headCount:=6317) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28892 28896 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28892 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=289) (marks:=531345815456) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row289

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
