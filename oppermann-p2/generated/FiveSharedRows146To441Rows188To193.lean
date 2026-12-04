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

namespace Row188

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row188-head.bin" 5913
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4773117, 168
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 168=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5913=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=168) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28076

private def rowFee : ℕ → ℕ := fees 28076 7577 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28488 28492 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208899510260 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208899510260 from fiveReceiptSum% 208899510260)

private theorem medium : middleWord rowFee=35908050608 := fiveReceiptSum% 35908050608

private theorem headCost : receiptPart 0 4377 headTerm=150961258310 := fiveMomentPart% 4377, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row188-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28076 rowFee≤530987065688 := by
  have middleCost : middleBudget words 512 28076 168≤7535524990 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28076 168≤127682721520 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28076) (d:=168) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28076) (d:=168) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28076) (a:=4377) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4377+j=7409+j+168 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4377+512+j=7921+j+168 by omega])
  have bound : (centeredDebit 28076 rowFee:ℝ)≤530987065688 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6713 stageAt ceilingAt) 0 5913=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6713 stageAt ceilingAt), 5913

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6713
    stageAt ceilingAt 0 5913=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6713
    0 5913 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28488 28492 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=188) (j:=42) (start:=7577) (headCount:=5913) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28488 28492 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28488 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=188) (marks:=530987065688) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row188

namespace Row189

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row189-head.bin" 5917
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4799529, 172
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 172=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5917=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=172) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28080

private def rowFee : ℕ → ℕ := fees 28080 7581 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28492 28496 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208901626638 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208901626638 from fiveReceiptSum% 208901626638)

private theorem medium : middleWord rowFee=35908475637 := fiveReceiptSum% 35908475637

private theorem headCost : receiptPart 0 4381 headTerm=151023125286 := fiveMomentPart% 4381, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row189-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28080 rowFee≤530990831628 := by
  have middleCost : middleBudget words 512 28080 172≤7530602753 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28080 172≤127627001314 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28080) (d:=172) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28080) (d:=172) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28080) (a:=4381) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4381+j=7409+j+172 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4381+512+j=7921+j+172 by omega])
  have bound : (centeredDebit 28080 rowFee:ℝ)≤530990831628 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6709 stageAt ceilingAt) 0 5917=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6709 stageAt ceilingAt), 5917

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6709
    stageAt ceilingAt 0 5917=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6709
    0 5917 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28492 28496 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=189) (j:=43) (start:=7581) (headCount:=5917) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28492 28496 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28492 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=189) (marks:=530990831628) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row189

namespace Row190

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row190-head.bin" 5921
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4825945, 176
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 176=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5921=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=176) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28084

private def rowFee : ℕ → ℕ := fees 28084 7585 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28496 28500 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208903742403 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208903742403 from fiveReceiptSum% 208903742403)

private theorem medium : middleWord rowFee=35908900541 := fiveReceiptSum% 35908900541

private theorem headCost : receiptPart 0 4385 headTerm=151084937383 := fiveMomentPart% 4385, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row190-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28084 rowFee≤530994587690 := by
  have middleCost : middleBudget words 512 28084 176≤7525685849 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28084 176≤127571321514 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28084) (d:=176) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28084) (d:=176) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28084) (a:=4385) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4385+j=7409+j+176 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4385+512+j=7921+j+176 by omega])
  have bound : (centeredDebit 28084 rowFee:ℝ)≤530994587690 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6705 stageAt ceilingAt) 0 5921=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6705 stageAt ceilingAt), 5921

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6705
    stageAt ceilingAt 0 5921=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6705
    0 5921 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28496 28500 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=190) (j:=44) (start:=7585) (headCount:=5921) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28496 28500 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28496 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=190) (marks:=530994587690) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row190

namespace Row191

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row191-head.bin" 5925
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4852365, 180
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 180=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5925=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=180) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28088

private def rowFee : ℕ → ℕ := fees 28088 7589 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28500 28504 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208905857578 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208905857578 from fiveReceiptSum% 208905857578)

private theorem medium : middleWord rowFee=35909325335 := fiveReceiptSum% 35909325335

private theorem headCost : receiptPart 0 4389 headTerm=151146694623 := fiveMomentPart% 4389, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row191-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28088 rowFee≤530998333884 := by
  have middleCost : middleBudget words 512 28088 180≤7520774271 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28088 180≤127515682077 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28088) (d:=180) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28088) (d:=180) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28088) (a:=4389) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4389+j=7409+j+180 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4389+512+j=7921+j+180 by omega])
  have bound : (centeredDebit 28088 rowFee:ℝ)≤530998333884 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6701 stageAt ceilingAt) 0 5925=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6701 stageAt ceilingAt), 5925

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6701
    stageAt ceilingAt 0 5925=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6701
    0 5925 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28500 28504 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=191) (j:=45) (start:=7589) (headCount:=5925) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28500 28504 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28500 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=191) (marks:=530998333884) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row191

namespace Row192

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row192-head.bin" 5929
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4878789, 184
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 184=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5929=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=184) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28092

private def rowFee : ℕ → ℕ := fees 28092 7593 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28504 28508 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208907972154 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208907972154 from fiveReceiptSum% 208907972154)

private theorem medium : middleWord rowFee=35909749999 := fiveReceiptSum% 35909749999

private theorem headCost : receiptPart 0 4393 headTerm=151208397128 := fiveMomentPart% 4393, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row192-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28092 rowFee≤531002070249 := by
  have middleCost : middleBudget words 512 28092 184≤7515868009 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28092 184≤127460082959 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28092) (d:=184) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28092) (d:=184) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28092) (a:=4393) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4393+j=7409+j+184 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4393+512+j=7921+j+184 by omega])
  have bound : (centeredDebit 28092 rowFee:ℝ)≤531002070249 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6697 stageAt ceilingAt) 0 5929=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6697 stageAt ceilingAt), 5929

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6697
    stageAt ceilingAt 0 5929=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6697
    0 5929 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28504 28508 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=192) (j:=46) (start:=7593) (headCount:=5929) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28504 28508 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28504 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=192) (marks:=531002070249) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row192

namespace Row193

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row193-head.bin" 5933
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 4905217, 188
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 188=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 5933=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=188) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28096

private def rowFee : ℕ → ℕ := fees 28096 7597 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 28508 28512 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=208910086111 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=208910086111 from fiveReceiptSum% 208910086111)

private theorem medium : middleWord rowFee=35910174545 := fiveReceiptSum% 35910174545

private theorem headCost : receiptPart 0 4397 headTerm=151270044964 := fiveMomentPart% 4397, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row193-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28096 rowFee≤531005796792 := by
  have middleCost : middleBudget words 512 28096 188≤7510967055 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28096 188≤127404524117 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28096) (d:=188) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28096) (d:=188) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28096) (a:=4397) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+4397+j=7409+j+188 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+4397+512+j=7921+j+188 by omega])
  have bound : (centeredDebit 28096 rowFee:ℝ)≤531005796792 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 6693 stageAt ceilingAt) 0 5933=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    6693 stageAt ceilingAt), 5933

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 6693
    stageAt ceilingAt 0 5933=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 6693
    0 5933 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 28508 28512 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=193) (j:=47) (start:=7597) (headCount:=5933) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 28508 28512 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 28508 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=193) (marks:=531005796792) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row193

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
