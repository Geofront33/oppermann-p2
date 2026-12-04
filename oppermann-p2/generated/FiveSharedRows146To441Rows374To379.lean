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

namespace Row374

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row374-head.bin" 6657
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9754569, 912
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 912=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6657=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=912) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28820

private def rowFee : ℕ → ℕ := fees 28820 8321 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29232 29236 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209283048942 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209283048942 from fiveReceiptSum% 209283048942)

private theorem medium : middleWord rowFee=35985076421 := fiveReceiptSum% 35985076421

private theorem headCost : receiptPart 0 5121 headTerm=161694957068 := fiveMomentPart% 5121, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row374-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28820 rowFee≤531637796918 := by
  have middleCost : middleBudget words 512 28820 912≤6703739488 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28820 912≤117970974999 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28820) (d:=912) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28820) (d:=912) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28820) (a:=5121) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5121+j=7409+j+912 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5121+512+j=7921+j+912 by omega])
  have bound : (centeredDebit 28820 rowFee:ℝ)≤531637796918 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5969 stageAt ceilingAt) 0 6657=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5969 stageAt ceilingAt), 6657

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5969
    stageAt ceilingAt 0 6657=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5969
    0 6657 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29232 29236 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=374) (j:=228) (start:=8321) (headCount:=6657) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29232 29236 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29232 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=374) (marks:=531637796918) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row374

namespace Row375

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row375-head.bin" 6661
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9781725, 916
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 916=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6661=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=916) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28824

private def rowFee : ℕ → ℕ := fees 28824 8325 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29236 29240 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209285057458 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209285057458 from fiveReceiptSum% 209285057458)

private theorem medium : middleWord rowFee=35985479792 := fiveReceiptSum% 35985479792

private theorem headCost : receiptPart 0 5125 headTerm=161748886805 := fiveMomentPart% 5125, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row375-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28824 rowFee≤531641191322 := by
  have middleCost : middleBudget words 512 28824 916≤6699682495 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28824 916≤117922084772 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28824) (d:=916) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28824) (d:=916) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28824) (a:=5125) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5125+j=7409+j+916 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5125+512+j=7921+j+916 by omega])
  have bound : (centeredDebit 28824 rowFee:ℝ)≤531641191322 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5965 stageAt ceilingAt) 0 6661=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5965 stageAt ceilingAt), 6661

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5965
    stageAt ceilingAt 0 6661=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5965
    0 6661 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29236 29240 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=375) (j:=229) (start:=8325) (headCount:=6661) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29236 29240 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29236 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=375) (marks:=531641191322) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row375

namespace Row376

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row376-head.bin" 6665
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9808885, 920
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 920=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6665=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=920) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28828

private def rowFee : ℕ → ℕ := fees 28828 8329 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29240 29244 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209287065433 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209287065433 from fiveReceiptSum% 209287065433)

private theorem medium : middleWord rowFee=35985883049 := fiveReceiptSum% 35985883049

private theorem headCost : receiptPart 0 5129 headTerm=161802772060 := fiveMomentPart% 5129, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row376-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28828 rowFee≤531644577941 := by
  have middleCost : middleBudget words 512 28828 920≤6695629544 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28828 920≤117873227855 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28828) (d:=920) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28828) (d:=920) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28828) (a:=5129) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5129+j=7409+j+920 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5129+512+j=7921+j+920 by omega])
  have bound : (centeredDebit 28828 rowFee:ℝ)≤531644577941 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5961 stageAt ceilingAt) 0 6665=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5961 stageAt ceilingAt), 6665

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5961
    stageAt ceilingAt 0 6665=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5961
    0 6665 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29240 29244 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=376) (j:=230) (start:=8329) (headCount:=6665) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29240 29244 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29240 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=376) (marks:=531644577941) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row376

namespace Row377

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row377-head.bin" 6669
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9836049, 924
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 924=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6669=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=924) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28832

private def rowFee : ℕ → ℕ := fees 28832 8333 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29244 29248 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209289072860 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209289072860 from fiveReceiptSum% 209289072860)

private theorem medium : middleWord rowFee=35986286195 := fiveReceiptSum% 35986286195

private theorem headCost : receiptPart 0 5133 headTerm=161856622148 := fiveMomentPart% 5133, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row377-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28832 rowFee≤531647966048 := by
  have middleCost : middleBudget words 512 28832 924≤6691580629 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28832 924≤117824404216 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28832) (d:=924) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28832) (d:=924) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28832) (a:=5133) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5133+j=7409+j+924 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5133+512+j=7921+j+924 by omega])
  have bound : (centeredDebit 28832 rowFee:ℝ)≤531647966048 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5957 stageAt ceilingAt) 0 6669=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5957 stageAt ceilingAt), 6669

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5957
    stageAt ceilingAt 0 6669=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5957
    0 6669 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29244 29248 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=377) (j:=231) (start:=8333) (headCount:=6669) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29244 29248 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29244 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=377) (marks:=531647966048) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row377

namespace Row378

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row378-head.bin" 6673
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9863217, 928
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 928=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6673=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=928) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28836

private def rowFee : ℕ → ℕ := fees 28836 8337 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29248 29252 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209291079717 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209291079717 from fiveReceiptSum% 209291079717)

private theorem medium : middleWord rowFee=35986689230 := fiveReceiptSum% 35986689230

private theorem headCost : receiptPart 0 5137 headTerm=161910437103 := fiveMomentPart% 5137, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row378-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28836 rowFee≤531651355616 := by
  have middleCost : middleBudget words 512 28836 928≤6687535745 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28836 928≤117775613821 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28836) (d:=928) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28836) (d:=928) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28836) (a:=5137) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5137+j=7409+j+928 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5137+512+j=7921+j+928 by omega])
  have bound : (centeredDebit 28836 rowFee:ℝ)≤531651355616 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5953 stageAt ceilingAt) 0 6673=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5953 stageAt ceilingAt), 6673

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5953
    stageAt ceilingAt 0 6673=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5953
    0 6673 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29248 29252 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=378) (j:=232) (start:=8337) (headCount:=6673) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29248 29252 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29248 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=378) (marks:=531651355616) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row378

namespace Row379

private def head : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row379-head.bin" 6677
private def suffixTape : ℕ := fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 9890389, 932
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-7409)
private def headStage : ℕ → ℕ := stagesWithPrefix 5745 commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap 7409 932=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 6677=true :=
  stagesWithPrefix_checked (size:=5745) (rest:=932) rfl commonHeadChecked suffixChecked

private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*28840

private def rowFee : ℕ → ℕ := fees 28840 8341 512 head.fee bandCeiling SharedTailNarrow.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages 29252 29256 12626 headStage envelope.stage narrow.stage

private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)=209293085989 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)=209293085989 from fiveReceiptSum% 209293085989)

private theorem medium : middleWord rowFee=35987092154 := fiveReceiptSum% 35987092154

private theorem headCost : receiptPart 0 5141 headTerm=161964216286 := fiveMomentPart% 5141, headTerm, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/row379-head-chunks.txt", 0

private theorem debitBound : centeredDebit 28840 rowFee≤531654745951 := by
  have middleCost : middleBudget words 512 28840 932≤6683494886 := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget SharedTailNarrow.words 19987 28840 932≤117726856636 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailNarrow.words,receiptWord,momentScale]
  have mid := (costMiddle (h:=28840) (d:=932) (by decide) (by decide)).trans middleCost
  have tail := (SharedTailNarrow.fee_budget (h:=28840) (d:=932) (by decide) (by decide)).trans tailCost
  have result := debit (h:=28840) (a:=5141) (b:=512) (c:=19987) head.fee bandCeiling SharedTailNarrow.ceiling
    rfl boundary (by decide) low medium headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+5141+j=7409+j+932 by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+5141+512+j=7921+j+932 by omega])
  have bound : (centeredDebit 28840 rowFee:ℝ)≤531654745951 := result.trans (by norm_num)
  exact_mod_cast bound

private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask 5949 stageAt ceilingAt) 0 6677=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    5949 stageAt ceilingAt), 6677

private theorem headLimits : sharedLimitCheck LimitArchive.bank 4 5949
    stageAt ceilingAt 0 6677=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask 5949
    0 6677 stageAt ceilingAt pooled


private theorem checked : checkRowThrough 29252 29256 cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:=379) (j:=233) (start:=8341) (headCount:=6677) (midCount:=512)
    head headStage bandCeiling SharedTailNarrow.ceiling (by decide) (by decide) (by decide) envelope narrow
    (by decide) (by decide) rfl middleRead narrow_ceiling headStages headLimits

theorem holds {n : ℕ} (inside : InFiniteScore 29252 29256 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 29252 LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=379) (marks:=531654745951) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row379

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea
   Head receipt SHA-256 7ce7c2803d7304fb2153c5d8c185d496825e899854a68aaba62e27223b562454 -/
