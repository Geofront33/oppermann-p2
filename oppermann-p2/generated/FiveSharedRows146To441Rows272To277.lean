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

namespace Row272

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row272-head.bin" 6249
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7005669, 504
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 504=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6249=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=504) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28412

private def rowFee : ℕ → ℕ := fees 28412 7913 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28824 28828 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209075208621 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209075208621 from fiveReceiptSum% 209075208621)

private theorem medium : middleWord rowFee=35943335965 := fiveReceiptSum% 35943335965

private theorem headCost : receiptPart 0 4713 headTerm=155989033199 := fiveMomentPart% 4713, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row272-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28412 rowFee≤531286523988 := by
  have middleCost : middleBudget words 512 28412 504≤7139889219 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28412 504≤123139056984 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28412) (d:=504) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28412) (d:=504) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28412) (a:=4713) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4713+j=7409+j+504 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4713+512+j=7921+j+504 by omega])
  have bound : (centeredDebit 28412 rowFee:ℝ)≤531286523988 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6377 stageAt ceilingAt) 0 6249=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6377 stageAt ceilingAt), 6249

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6377
    stageAt ceilingAt 0 6249=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6377
    0 6249 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28824 28828 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=272) (j:=126) (start:=7913) (headCount:=6249) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28824 28828 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28824 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=272) (marks:=531286523988) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row272

namespace Row273

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row273-head.bin" 6253
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7032417, 508
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 508=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6253=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=508) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28416

private def rowFee : ℕ → ℕ := fees 28416 7917 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28828 28832 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209077275228 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209077275228 from fiveReceiptSum% 209077275228)

private theorem medium : middleWord rowFee=35943751002 := fiveReceiptSum% 35943751002

private theorem headCost : receiptPart 0 4717 headTerm=156047019997 := fiveMomentPart% 4717, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row273-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28416 rowFee≤531290019018 := by
  have middleCost : middleBudget words 512 28416 508≤7135387577 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28416 508≤123086585214 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28416) (d:=508) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28416) (d:=508) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28416) (a:=4717) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4717+j=7409+j+508 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4717+512+j=7921+j+508 by omega])
  have bound : (centeredDebit 28416 rowFee:ℝ)≤531290019018 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6373 stageAt ceilingAt) 0 6253=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6373 stageAt ceilingAt), 6253

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6373
    stageAt ceilingAt 0 6253=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6373
    0 6253 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28828 28832 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=273) (j:=127) (start:=7917) (headCount:=6253) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28828 28832 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28828 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=273) (marks:=531290019018) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row273

namespace Row274

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row274-head.bin" 6257
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7059169, 512
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 512=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6257=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=512) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28420

private def rowFee : ℕ → ℕ := fees 28420 7921 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28832 28836 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209079341281 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209079341281 from fiveReceiptSum% 209079341281)

private theorem medium : middleWord rowFee=35944165922 := fiveReceiptSum% 35944165922

private theorem headCost : receiptPart 0 4721 headTerm=156104967363 := fiveMomentPart% 4721, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row274-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28420 rowFee≤531293515603 := by
  have middleCost : middleBudget words 512 28420 512≤7130890626 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28420 512≤123034150411 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28420) (d:=512) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28420) (d:=512) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28420) (a:=4721) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4721+j=7409+j+512 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4721+512+j=7921+j+512 by omega])
  have bound : (centeredDebit 28420 rowFee:ℝ)≤531293515603 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6369 stageAt ceilingAt) 0 6257=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6369 stageAt ceilingAt), 6257

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6369
    stageAt ceilingAt 0 6257=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6369
    0 6257 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28832 28836 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=274) (j:=128) (start:=7921) (headCount:=6257) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28832 28836 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28832 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=274) (marks:=531293515603) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row274

namespace Row275

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row275-head.bin" 6261
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7085925, 516
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 516=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6261=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=516) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28424

private def rowFee : ℕ → ℕ := fees 28424 7925 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28836 28840 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209081406728 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209081406728 from fiveReceiptSum% 209081406728)

private theorem medium : middleWord rowFee=35944580731 := fiveReceiptSum% 35944580731

private theorem headCost : receiptPart 0 4725 headTerm=156162874683 := fiveMomentPart% 4725, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row275-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28424 rowFee≤531297013038 := by
  have middleCost : middleBudget words 512 28424 516≤7126398359 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28424 516≤122981752537 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28424) (d:=516) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28424) (d:=516) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28424) (a:=4725) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4725+j=7409+j+516 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4725+512+j=7921+j+516 by omega])
  have bound : (centeredDebit 28424 rowFee:ℝ)≤531297013038 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6365 stageAt ceilingAt) 0 6261=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6365 stageAt ceilingAt), 6261

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6365
    stageAt ceilingAt 0 6261=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6365
    0 6261 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28836 28840 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=275) (j:=129) (start:=7925) (headCount:=6261) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28836 28840 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28836 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=275) (marks:=531297013038) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row275

namespace Row276

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row276-head.bin" 6265
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7112685, 520
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 520=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6265=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=520) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28428

private def rowFee : ℕ → ℕ := fees 28428 7929 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28840 28844 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209083471606 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209083471606 from fiveReceiptSum% 209083471606)

private theorem medium : middleWord rowFee=35944995411 := fiveReceiptSum% 35944995411

private theorem headCost : receiptPart 0 4729 headTerm=156220733025 := fiveMomentPart% 4729, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row276-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28428 rowFee≤531300502366 := by
  have middleCost : middleBudget words 512 28428 520≤7121910770 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28428 520≤122929391554 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28428) (d:=520) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28428) (d:=520) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28428) (a:=4729) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4729+j=7409+j+520 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4729+512+j=7921+j+520 by omega])
  have bound : (centeredDebit 28428 rowFee:ℝ)≤531300502366 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6361 stageAt ceilingAt) 0 6265=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6361 stageAt ceilingAt), 6265

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6361
    stageAt ceilingAt 0 6265=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6361
    0 6265 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28840 28844 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=276) (j:=130) (start:=7929) (headCount:=6265) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28840 28844 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28840 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=276) (marks:=531300502366) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row276

namespace Row277

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row277-head.bin" 6269
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 7139449, 524
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 524=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6269=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=524) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28432

private def rowFee : ℕ → ℕ := fees 28432 7933 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28844 28848 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209085535902 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209085535902 from fiveReceiptSum% 209085535902)

private theorem medium : middleWord rowFee=35945409989 := fiveReceiptSum% 35945409989

private theorem headCost : receiptPart 0 4733 headTerm=156278552105 := fiveMomentPart% 4733, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row277-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28432 rowFee≤531303993269 := by
  have middleCost : middleBudget words 512 28432 524≤7117427851 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28432 524≤122877067422 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28432) (d:=524) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28432) (d:=524) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28432) (a:=4733) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4733+j=7409+j+524 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4733+512+j=7921+j+524 by omega])
  have bound : (centeredDebit 28432 rowFee:ℝ)≤531303993269 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6357 stageAt ceilingAt) 0 6269=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6357 stageAt ceilingAt), 6269

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6357
    stageAt ceilingAt 0 6269=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6357
    0 6269 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28844 28848 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=277) (j:=131) (start:=7933) (headCount:=6269) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28844 28848 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28844 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=277) (marks:=531303993269) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row277

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
