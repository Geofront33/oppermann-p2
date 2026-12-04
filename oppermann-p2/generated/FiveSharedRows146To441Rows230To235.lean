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

namespace Row230

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row230-head.bin" 6081
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5885865, 336
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 336=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6081=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=336) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28244

private def rowFee : ℕ → ℕ := fees 28244 7745 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28656 28660 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208987881970 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208987881970 from fiveReceiptSum% 208987881970)

private theorem medium : middleWord rowFee=35925798219 := fiveReceiptSum% 35925798219

private theorem headCost : receiptPart 0 4545 headTerm=153514990631 := fiveMomentPart% 4545, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row230-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28244 rowFee≤531138730674 := by
  have middleCost : middleBudget words 512 28244 336≤7333289488 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28244 336≤125376770366 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28244) (d:=336) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28244) (d:=336) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28244) (a:=4545) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4545+j=7409+j+336 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4545+512+j=7921+j+336 by omega])
  have bound : (centeredDebit 28244 rowFee:ℝ)≤531138730674 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6545 stageAt ceilingAt) 0 6081=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6545 stageAt ceilingAt), 6081

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6545
    stageAt ceilingAt 0 6081=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6545
    0 6081 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28656 28660 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=230) (j:=84) (start:=7745) (headCount:=6081) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28656 28660 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28656 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=230) (marks:=531138730674) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row230

namespace Row231

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row231-head.bin" 6085
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5912445, 340
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 340=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6085=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=340) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28248

private def rowFee : ℕ → ℕ := fees 28248 7749 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28660 28664 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208989973245 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208989973245 from fiveReceiptSum% 208989973245)

private theorem medium : middleWord rowFee=35926218209 := fiveReceiptSum% 35926218209

private theorem headCost : receiptPart 0 4549 headTerm=153574788479 := fiveMomentPart% 4549, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row231-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28248 rowFee≤531142274721 := by
  have middleCost : middleBudget words 512 28248 340≤7328584288 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28248 340≤125322710500 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28248) (d:=340) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28248) (d:=340) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28248) (a:=4549) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4549+j=7409+j+340 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4549+512+j=7921+j+340 by omega])
  have bound : (centeredDebit 28248 rowFee:ℝ)≤531142274721 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6541 stageAt ceilingAt) 0 6085=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6541 stageAt ceilingAt), 6085

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6541
    stageAt ceilingAt 0 6085=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6541
    0 6085 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28660 28664 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=231) (j:=85) (start:=7749) (headCount:=6085) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28660 28664 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28660 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=231) (marks:=531142274721) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row231

namespace Row232

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row232-head.bin" 6089
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5939029, 344
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 344=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6089=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=344) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28252

private def rowFee : ℕ → ℕ := fees 28252 7753 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28664 28668 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208992063961 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208992063961 from fiveReceiptSum% 208992063961)

private theorem medium : middleWord rowFee=35926638084 := fiveReceiptSum% 35926638084

private theorem headCost : receiptPart 0 4553 headTerm=153634535212 := fiveMomentPart% 4553, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row232-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28252 rowFee≤531145810611 := by
  have middleCost : middleBudget words 512 28252 344≤7323884087 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28252 344≤125268689267 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28252) (d:=344) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28252) (d:=344) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28252) (a:=4553) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4553+j=7409+j+344 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4553+512+j=7921+j+344 by omega])
  have bound : (centeredDebit 28252 rowFee:ℝ)≤531145810611 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6537 stageAt ceilingAt) 0 6089=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6537 stageAt ceilingAt), 6089

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6537
    stageAt ceilingAt 0 6089=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6537
    0 6089 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28664 28668 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=232) (j:=86) (start:=7753) (headCount:=6089) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28664 28668 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28664 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=232) (marks:=531145810611) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row232

namespace Row233

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row233-head.bin" 6093
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5965617, 348
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 348=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6093=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=348) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28256

private def rowFee : ℕ → ℕ := fees 28256 7757 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28668 28672 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208994154032 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208994154032 from fiveReceiptSum% 208994154032)

private theorem medium : middleWord rowFee=35927057835 := fiveReceiptSum% 35927057835

private theorem headCost : receiptPart 0 4557 headTerm=153694240583 := fiveMomentPart% 4557, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row233-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28256 rowFee≤531149347955 := by
  have middleCost : middleBudget words 512 28256 348≤7319188878 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28256 348≤125214706627 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28256) (d:=348) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28256) (d:=348) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28256) (a:=4557) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4557+j=7409+j+348 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4557+512+j=7921+j+348 by omega])
  have bound : (centeredDebit 28256 rowFee:ℝ)≤531149347955 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6533 stageAt ceilingAt) 0 6093=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6533 stageAt ceilingAt), 6093

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6533
    stageAt ceilingAt 0 6093=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6533
    0 6093 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28668 28672 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=233) (j:=87) (start:=7757) (headCount:=6093) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28668 28672 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28668 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=233) (marks:=531149347955) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row233

namespace Row234

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row234-head.bin" 6097
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 5992209, 352
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 352=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6097=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=352) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28260

private def rowFee : ℕ → ℕ := fees 28260 7761 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28672 28676 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208996243531 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208996243531 from fiveReceiptSum% 208996243531)

private theorem medium : middleWord rowFee=35927477467 := fiveReceiptSum% 35927477467

private theorem headCost : receiptPart 0 4561 headTerm=153753904774 := fiveMomentPart% 4561, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row234-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28260 rowFee≤531152886963 := by
  have middleCost : middleBudget words 512 28260 352≤7314498652 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28260 352≤125160762539 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28260) (d:=352) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28260) (d:=352) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28260) (a:=4561) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4561+j=7409+j+352 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4561+512+j=7921+j+352 by omega])
  have bound : (centeredDebit 28260 rowFee:ℝ)≤531152886963 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6529 stageAt ceilingAt) 0 6097=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6529 stageAt ceilingAt), 6097

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6529
    stageAt ceilingAt 0 6097=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6529
    0 6097 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28672 28676 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=234) (j:=88) (start:=7761) (headCount:=6097) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28672 28676 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28672 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=234) (marks:=531152886963) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row234

namespace Row235

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row235-head.bin" 6101
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 6018805, 356
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 356=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6101=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=356) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28264

private def rowFee : ℕ → ℕ := fees 28264 7765 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28676 28680 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208998332448 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208998332448 from fiveReceiptSum% 208998332448)

private theorem medium : middleWord rowFee=35927896982 := fiveReceiptSum% 35927896982

private theorem headCost : receiptPart 0 4565 headTerm=153813526906 := fiveMomentPart% 4565, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row235-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28264 rowFee≤531156426700 := by
  have middleCost : middleBudget words 512 28264 356≤7309813402 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28264 356≤125106856962 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28264) (d:=356) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28264) (d:=356) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28264) (a:=4565) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4565+j=7409+j+356 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4565+512+j=7921+j+356 by omega])
  have bound : (centeredDebit 28264 rowFee:ℝ)≤531156426700 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6525 stageAt ceilingAt) 0 6101=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6525 stageAt ceilingAt), 6101

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6525
    stageAt ceilingAt 0 6101=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6525
    0 6101 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28676 28680 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=235) (j:=89) (start:=7765) (headCount:=6101) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28676 28680 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28676 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=235) (marks:=531156426700) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row235

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
