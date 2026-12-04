import OppermannP2.HalfTerminalFiveSharedMiddleRowCosts
import OppermannP2.HalfTerminalFiveSharedTailReceipts
import OppermannP2.HalfTerminalFiveLimitArchiveLengths
import OppermannP2.HalfTerminalFiveSharedReceipts

/-! Four actual rows share one eligible middle envelope, two moment budgets,
and the original low-score fee receipts. -/

namespace OppermannP2.HalfTerminalFive.SharedMiddlePilot

open LegendreP2.Elementary (up)
open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords
open private receiptLevel receiptLevel_eq from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 200000000

private abbrev cap : ℕ := WitnessMap.horizon

private def middleEnvelope : SharedMiddle LimitArchive.limits 26608 16 11378 15474 cap where
  stage := receipt.stage
  ceiling := receipt.ceiling
  receipt a early late := by
    obtain ⟨used, eligible, offer⟩ := receipt.receipt a early late
    exact ⟨used.trans (by decide),eligible,offer⟩

private def widenTail {limits : ℕ → Limits} {span first last : ℕ}
    (tail : SharedTail limits span first) (within : first≤last) : SharedTail limits span last where
  stage := tail.stage
  ceiling := tail.ceiling
  receipt a early late := by
    obtain ⟨used, offer⟩ := tail.receipt a early late
    exact ⟨used.trans within,offer⟩

private noncomputable def tailEnvelope : SharedTail LimitArchive.limits 16 cap :=
  widenTail LimitArchive.Wide.tail (by decide)

private theorem head_claim {i count k : ℕ} (head : FeeBlocks) (heads : ℕ → ℕ)
    (live : i<442) (span : rowRight i-rowLeft i=16)
    (stages : SharedReceipts.checkStages heads cap 1664 count=true)
    (checked : sharedLimitCheck LimitArchive.bank 16 (referenceAddress (rowLeft i) 1664)
      (fun j => heads (1664+j)) (fun j => head.fee (1664+j)*(rowRight i-416)) 0 count=true)
    (active : 1664≤k) (within : k<1664+count) (below : k<rowRight i-416) :
    heads k≤cap ∧ rowClaim (rowLeft i) (rowRight i) k head.fee heads LimitArchive.limits := by
  have included : k∈List.range' 1664 count := List.mem_range'_1.mpr ⟨active,within⟩
  have accepted := of_decide_eq_true (List.all_eq_true.mp stages k included)
  apply rowClaim_of_receipt live le_rfl active below accepted.1
    (fun _ => (receiptLevel_eq _).ge.trans accepted.2)
  have fit : k-1664<0+count := by omega
  have lookup := sharedLimitCheck_sound (j:=k-1664) (Nat.zero_le _) fit checked
  rw [Nat.add_sub_of_le active] at lookup
  have same : referenceAddress (rowLeft i) 1664+(k-1664)=referenceAddress (rowLeft i) k := by
    unfold referenceAddress
    omega
  rw [same] at lookup
  rw [span]
  exact lookup

noncomputable def stages (d : ℕ) (heads : ℕ → ℕ) : ℕ → ℕ :=
  useSharedTail (26608+d) (26624+d)
    (useSharedMiddle (26608+d) 11378 heads middleEnvelope.stage) tailEnvelope.stage

private theorem fees_eq_envelope (head : FeeBlocks) {d : ℕ} (shift : d≤48) :
    fees head d =
      useSharedTail (26608+d) (26624+d)
        (useSharedMiddle (26608+d) 11378 head.fee (fun a => up (middleEnvelope.ceiling a) (26208+d)))
        (fun a => up (tailEnvelope.ceiling a) (26208+d)) := by
  funext k
  have rowSpan : 26624+d-(26608+d)=16 := by omega
  have addr : referenceAddress (26608+d) k=6929-d+k := by
    unfold referenceAddress
    omega
  unfold fees useSharedTail useSharedMiddle
  dsimp only
  rw [rowSpan,addr,show sharedStart 16=15474 by decide]
  by_cases late : 8545+d≤k
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [tailEnvelope,widenTail,LimitArchive.Wide.tail,sharedTailOfCheckedLimits]
    rw [show 6929-d+k-15474=k-(8545+d) by omega]
  · rw [ite_eq_right (by omega : ¬15474≤6929-d+k)]
    by_cases middle : 4449+d≤k
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
      unfold bandCeiling
      rw [ite_eq_left (by omega)]
      simp only [middleEnvelope]
      rw [show 11378+(k-(4449+d))=6929-d+k by omega]
    · rw [ite_eq_left (by omega),ite_eq_right (by omega)]

private theorem all_claims {i t d count : ℕ} (head : FeeBlocks) (heads : ℕ → ℕ)
    (live : i<442) (shift : d≤48) (step : d=16*t)
    (rowLo : rowLeft i=26608+d) (rowHi : rowRight i=26624+d)
    (headLen : count=2785+d)
    (headStages : SharedReceipts.checkStages heads cap 1664 count=true)
    (headLimits : sharedLimitCheck LimitArchive.bank 16 (referenceAddress (rowLeft i) 1664)
      (fun j => heads (1664+j)) (fun j => head.fee (1664+j)*(rowRight i-416)) 0 count=true) :
    checkRowThrough (rowLeft i) (rowRight i) cap (fees head d) (stages d heads)
      LimitArchive.limits=true := by
  have span : rowRight i-rowLeft i=16 := by omega
  have atLeft : rowLeft i=26608+16*t := by omega
  have headOk k (active : 1664≤k) (below : k<rowRight i-416)
      (early : referenceAddress (rowLeft i) k<11378) :
      heads k≤cap ∧ rowClaim (rowLeft i) (rowRight i) k head.fee heads LimitArchive.limits := by
    have atScore : k<1664+count := by unfold referenceAddress at early; omega
    exact head_claim head heads live span headStages headLimits active atScore below
  have checked := checkRowThrough_of_sharedMiddle_and_tail (i:=i) live le_rfl atLeft span
    middleEnvelope tailEnvelope head.fee heads headOk
  rw [rowLo,rowHi] at checked ⊢
  rw [show 26624+d-416=26208+d by omega] at checked
  rw [fees_eq_envelope head shift]
  exact checked

private def tape39 : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 944736, 2785

private def heads39 (k : ℕ) : ℕ := StageCap.digit tape39 (k-1664)

private def scoreStages39 (j : ℕ) : ℕ := heads39 (1664+j)

private def ceilings39 (j : ℕ) : ℕ := head39.fee (1664+j)*26208

private theorem headStages39 : SharedReceipts.checkStages heads39 cap 1664 2785=true :=
  fiveReceiptTrue%

namespace HeadLimits39

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16 8593 scoreStages39 ceilings39 0 2785=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8593, scoreStages39, ceilings39, 2785

theorem checked :
    sharedLimitCheck LimitArchive.bank 16 8593 scoreStages39 ceilings39 0 2785=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8593 scoreStages39 ceilings39 0 2785).symm.trans cached

end HeadLimits39

theorem checked39 :
    checkRowThrough 26608 26624 cap (fees head39 0) (stages 0 heads39)
      LimitArchive.limits=true :=
  all_claims (i:=39) (t:=0) (count:=2785)
    head39 heads39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    headStages39 HeadLimits39.checked

theorem row39 {n : ℕ} (band : InFiniteScore 26608 26624 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26608 LimitArchive.limits 0 (cap+1)) :
    HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=39) (marks:=529333760555) (by decide) band
    (fees head39 0) (stages 0 heads39) LimitArchive.limits checked39 observed debit39 ?_
  rw [baseWord,lane_eq]
  decide +kernel

#print axioms row39

private def tape40 : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 969280, 2801

private def heads40 (k : ℕ) : ℕ := StageCap.digit tape40 (k-1664)

private def scoreStages40 (j : ℕ) : ℕ := heads40 (1664+j)

private def ceilings40 (j : ℕ) : ℕ := head40.fee (1664+j)*26224

private theorem headStages40 : SharedReceipts.checkStages heads40 cap 1664 2801=true :=
  fiveReceiptTrue%

namespace HeadLimits40

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16 8577 scoreStages40 ceilings40 0 2801=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8577, scoreStages40, ceilings40, 2801

theorem checked :
    sharedLimitCheck LimitArchive.bank 16 8577 scoreStages40 ceilings40 0 2801=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8577 scoreStages40 ceilings40 0 2801).symm.trans cached

end HeadLimits40

theorem checked40 :
    checkRowThrough 26624 26640 cap (fees head40 16) (stages 16 heads40)
      LimitArchive.limits=true :=
  all_claims (i:=40) (t:=1) (count:=2801)
    head40 heads40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    headStages40 HeadLimits40.checked

theorem row40 {n : ℕ} (band : InFiniteScore 26624 26640 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26624 LimitArchive.limits 0 (cap+1)) :
    HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=40) (marks:=529495346190) (by decide) band
    (fees head40 16) (stages 16 heads40) LimitArchive.limits checked40 observed debit40 ?_
  rw [baseWord,lane_eq]
  decide +kernel

#print axioms row40

private def tape41 : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 993840, 2817

private def heads41 (k : ℕ) : ℕ := StageCap.digit tape41 (k-1664)

private def scoreStages41 (j : ℕ) : ℕ := heads41 (1664+j)

private def ceilings41 (j : ℕ) : ℕ := head41.fee (1664+j)*26240

private theorem headStages41 : SharedReceipts.checkStages heads41 cap 1664 2817=true :=
  fiveReceiptTrue%

namespace HeadLimits41

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16 8561 scoreStages41 ceilings41 0 2817=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8561, scoreStages41, ceilings41, 2817

theorem checked :
    sharedLimitCheck LimitArchive.bank 16 8561 scoreStages41 ceilings41 0 2817=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8561 scoreStages41 ceilings41 0 2817).symm.trans cached

end HeadLimits41

theorem checked41 :
    checkRowThrough 26640 26656 cap (fees head41 32) (stages 32 heads41)
      LimitArchive.limits=true :=
  all_claims (i:=41) (t:=2) (count:=2817)
    head41 heads41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    headStages41 HeadLimits41.checked

theorem row41 {n : ℕ} (band : InFiniteScore 26640 26656 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26640 LimitArchive.limits 0 (cap+1)) :
    HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=41) (marks:=529654569131) (by decide) band
    (fees head41 32) (stages 32 heads41) LimitArchive.limits checked41 observed debit41 ?_
  rw [baseWord,lane_eq]
  decide +kernel

#print axioms row41

private def tape42 : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 1018416, 2833

private def heads42 (k : ℕ) : ℕ := StageCap.digit tape42 (k-1664)

private def scoreStages42 (j : ℕ) : ℕ := heads42 (1664+j)

private def ceilings42 (j : ℕ) : ℕ := head42.fee (1664+j)*26256

private theorem headStages42 : SharedReceipts.checkStages heads42 cap 1664 2833=true :=
  fiveReceiptTrue%

namespace HeadLimits42

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16 8545 scoreStages42 ceilings42 0 2833=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 8545, scoreStages42, ceilings42, 2833

theorem checked :
    sharedLimitCheck LimitArchive.bank 16 8545 scoreStages42 ceilings42 0 2833=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 8545 scoreStages42 ceilings42 0 2833).symm.trans cached

end HeadLimits42

theorem checked42 :
    checkRowThrough 26656 26672 cap (fees head42 48) (stages 48 heads42)
      LimitArchive.limits=true :=
  all_claims (i:=42) (t:=3) (count:=2833)
    head42 heads42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    headStages42 HeadLimits42.checked

theorem row42 {n : ℕ} (band : InFiniteScore 26656 26672 n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26656 LimitArchive.limits 0 (cap+1)) :
    HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:=42) (marks:=529811446598) (by decide) band
    (fees head42 48) (stages 48 heads42) LimitArchive.limits checked42 observed debit42 ?_
  rw [baseWord,lane_eq]
  decide +kernel

#print axioms row42

end OppermannP2.HalfTerminalFive.SharedMiddlePilot
