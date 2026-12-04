import OppermannP2.HalfTerminalFiveSharedMiddle
import OppermannP2.HalfTerminalFiveSharedTailReceipts
import OppermannP2.HalfTerminalFiveLimitArchiveLengths
import OppermannP2.HalfTerminalFiveSharedReceipts

/-! Common receipts and debit bounds for adjacent five-column rows of equal rowWidth. -/

namespace OppermannP2.HalfTerminalFive.SharedBatch

open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee centeredUpperTicks centeredPrecision centeredSuffix lowWord middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget
open private sum_range_eq_word from OppermannP2.HalfTerminalFiveMomentReceipts
open private receiptLevel receiptLevel_eq from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 1500000

abbrev cap := WitnessMap.horizon

def checkMiddle (base span first count : ℕ) (stages : ℕ → ℕ) : Bool :=
  (List.range count).all fun j =>
    decide (stages j ≤ cap ∧ receiptLevel (stages j) ≤ firstReaderScore base span (first+j))

def middleOfChecks {base span first count : ℕ} (stages ceiling : ℕ → ℕ)
    (ends : first+count=sharedStart span)
    (eligible : checkMiddle base span first count stages=true)
    (checked : sharedLimitCheck LimitArchive.bank span first stages ceiling 0 count=true) :
    SharedMiddle LimitArchive.limits base span first (sharedStart span) cap where
  stage a := stages (a-first)
  ceiling a := ceiling (a-first)
  receipt a early late := by
    have live : a-first < count := by omega
    obtain ⟨used, height⟩ := of_decide_eq_true
      (List.all_eq_true.mp eligible _ (List.mem_range.mpr live))
    have bound := sharedLimitCheck_sound (j:=a-first) (Nat.zero_le _) (by simpa using live) checked
    rw [Nat.add_sub_of_le early] at height bound
    exact ⟨used, (receiptLevel_eq _).ge.trans height, bound⟩

def widenTail {span first : ℕ} (tail : SharedTail LimitArchive.limits span first)
    (within : first ≤ cap) : SharedTail LimitArchive.limits span cap where
  stage := tail.stage
  ceiling := tail.ceiling
  receipt a early late := by
    obtain ⟨used, offer⟩ := tail.receipt a early late
    exact ⟨used.trans within, offer⟩

noncomputable def wide : SharedTail LimitArchive.limits 16 cap :=
  widenTail LimitArchive.Wide.tail (by decide)

noncomputable def narrow : SharedTail LimitArchive.limits 4 cap :=
  widenTail LimitArchive.Narrow.tail (by decide)

theorem wide_ceiling (j : ℕ) : wide.ceiling (15474+j)=SharedTailWide.ceiling j := by
  simp only [wide,widenTail,LimitArchive.Wide.tail,sharedTailOfCheckedLimits,Nat.add_sub_cancel_left]

theorem narrow_ceiling (j : ℕ) : narrow.ceiling (13138+j)=SharedTailNarrow.ceiling j := by
  simp only [narrow,widenTail,LimitArchive.Narrow.tail,sharedTailOfCheckedLimits,Nat.add_sub_cancel_left]

private theorem head_claim {i span count k : ℕ} (head : FeeBlocks) (heads : ℕ → ℕ)
    (live : i < 442) (rowWidth : rowRight i-rowLeft i=span)
    (stages : SharedReceipts.checkStages heads cap 1664 count=true)
    (checked : sharedLimitCheck LimitArchive.bank span (referenceAddress (rowLeft i) 1664)
      (fun j => heads (1664+j)) (fun j => head.fee (1664+j)*(rowRight i-416)) 0 count=true)
    (active : 1664 ≤ k) (within : k < 1664+count) (below : k < rowRight i-416) :
    heads k ≤ cap ∧ rowClaim (rowLeft i) (rowRight i) k head.fee heads LimitArchive.limits := by
  have included : k∈List.range' 1664 count := List.mem_range'_1.mpr ⟨active,within⟩
  have accepted := of_decide_eq_true (List.all_eq_true.mp stages k included)
  apply rowClaim_of_receipt live le_rfl active below accepted.1
    (fun _ => (receiptLevel_eq _).ge.trans accepted.2)
  have fit : k-1664 < 0+count := by omega
  have lookup := sharedLimitCheck_sound (j:=k-1664) (Nat.zero_le _) fit checked
  rw [Nat.add_sub_of_le active] at lookup
  have same : referenceAddress (rowLeft i) 1664+(k-1664)=referenceAddress (rowLeft i) k := by
    unfold referenceAddress
    omega
  rw [same] at lookup
  rw [rowWidth]
  exact lookup

def fees (h first midCount : ℕ) (head middle tail : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < first then head k
  else if k < first+midCount then up (middle (k-first)) h
  else up (tail (k-(first+midCount))) h

def stages (lo hi first : ℕ) (head mid tail : ℕ → ℕ) : ℕ → ℕ :=
  useSharedTail lo hi (useSharedMiddle lo first head mid) tail

theorem check_row {i j base span first start midCount headCount : ℕ}
    (head : FeeBlocks) (heads midCeiling tailCeiling : ℕ → ℕ)
    (live : i < 442) (left : rowLeft i=base+span*j) (rowWidth : rowRight i-rowLeft i=span)
    (middle : SharedMiddle LimitArchive.limits base span first (sharedStart span) cap)
    (tail : SharedTail LimitArchive.limits span cap)
    (starts : referenceAddress (rowLeft i) start=first) (ends : first+midCount=sharedStart span)
    (headLength : 1664+headCount=start)
    (middleRead : ∀ k < midCount, middle.ceiling (first+k)=midCeiling k)
    (tailRead : ∀ k, tail.ceiling (sharedStart span+k)=tailCeiling k)
    (headStages : SharedReceipts.checkStages heads cap 1664 headCount=true)
    (headLimits : sharedLimitCheck LimitArchive.bank span (referenceAddress (rowLeft i) 1664)
      (fun k => heads (1664+k)) (fun k => head.fee (1664+k)*(rowRight i-416)) 0 headCount=true) :
    checkRowThrough (rowLeft i) (rowRight i) cap
      (fees (rowRight i-416) start midCount head.fee midCeiling tailCeiling)
      (stages (rowLeft i) (rowRight i) first heads middle.stage tail.stage) LimitArchive.limits=true := by
  have headOk k (active : 1664 ≤ k) (below : k < rowRight i-416)
      (early : referenceAddress (rowLeft i) k < first) :
      heads k ≤ cap ∧ rowClaim (rowLeft i) (rowRight i) k head.fee heads LimitArchive.limits := by
    have atScore : k < 1664+headCount := by
      unfold referenceAddress at starts early
      omega
    exact head_claim head heads live rowWidth headStages headLimits active atScore below
  have checked := checkRowThrough_of_sharedMiddle_and_tail (i:=i) live le_rfl left rowWidth
    middle tail head.fee heads headOk
  have price : fees (rowRight i-416) start midCount head.fee midCeiling tailCeiling =
      useSharedTail (rowLeft i) (rowRight i)
        (useSharedMiddle (rowLeft i) first head.fee (fun a => up (middle.ceiling a) (rowRight i-416)))
        (fun a => up (tail.ceiling a) (rowRight i-416)) := by
    funext k
    unfold fees useSharedTail useSharedMiddle
    dsimp only
    rw [rowWidth]
    have address := starts
    unfold referenceAddress at address ⊢
    by_cases late : start+midCount ≤ k
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [show 33536-rowLeft i+(k+1)=sharedStart span+(k-(start+midCount)) by omega, tailRead]
    · rw [ite_eq_right (by omega : ¬sharedStart span ≤ 33536-rowLeft i+(k+1))]
      by_cases mid : start ≤ k
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [show 33536-rowLeft i+(k+1)=first+(k-start) by omega, middleRead _ (by omega)]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [price]
  exact checked

def fallingTicks (first : ℕ) (shifts : List ℕ) (j : ℕ) : ℕ :=
  (shifts.map fun shift => centeredUpperTicks (first+j+shift+1)).foldr max 0

private theorem ticks_fit (k : ℕ) : centeredUpperTicks k ≤ centeredPrecision := by
  unfold centeredUpperTicks
  split_ifs
  · decide
  · exact (min_le_left _ _).trans (by decide)

private theorem chosen_ticks {first shift : ℕ} {shifts : List ℕ} (chosen : shift∈shifts) (j : ℕ) :
    centeredUpperTicks (first+j+shift+1) ≤ fallingTicks first shifts j := by
  induction shifts with
  | nil => simp at chosen
  | cons d shifts ih =>
    rw [List.mem_cons] at chosen
    unfold fallingTicks
    simp only [List.map_cons,List.foldr_cons]
    rcases chosen with rfl | later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

private theorem falling_fits (first : ℕ) (shifts : List ℕ) (j : ℕ) :
    fallingTicks first shifts j ≤ centeredPrecision := by
  induction shifts with
  | nil => exact Nat.zero_le _
  | cons d shifts ih => exact max_le (ticks_fit _) ih

noncomputable def middleBudget (words : List ℕ) (count h d : ℕ) : ℝ :=
  momentBudget words d/h+(receiptWord words 9:ℝ)/h/10^12+
  (receiptWord words 10:ℝ)/h/12001+6*count

theorem middle_cost {first count height shift : ℕ} {shifts words : List ℕ} {ceiling : ℕ → ℕ}
    (pos : 0 < first) (heightPos : 0 < height) (chosen : shift∈shifts)
    (moments : ∀ r < 9, receiptWord words r=momentWordAt first count ceiling r)
    (fall : receiptPart 0 count (fun j => (ceiling j-ceiling (j+1))*fallingTicks first shifts j)=
      receiptWord words 9)
    (rise : receiptPart 0 count (variationTerm ceiling false)=receiptWord words 10) :
    (∑ j∈range count, (centeredFee (first+j+shift)
      (up (ceiling j) height) (up (ceiling (j+1)) height):ℝ)) ≤ 
      middleBudget words count height shift := by
  have domain (j : ℕ) (_ : j∈range count) :
      (0:ℝ) < ((first+j:ℕ):ℝ) ∧ ((first+j+shift:ℕ):ℝ)=((first+j:ℕ):ℝ)+shift :=
    ⟨by exact_mod_cast (by omega : 0 < first+j), by norm_cast⟩
  have fee := centeredFee_envelope_sum_le (range count) (fun j => first+j+shift)
    ceiling (fun j => ceiling (j+1)) (fallingTicks first shifts) (fun j => (first+j:ℕ)) heightPos
    (Nat.cast_nonneg (α:=ℝ) shift) domain (fun j _ => ⟨chosen_ticks chosen j, falling_fits _ _ _⟩)
  have decreases : (∑ j∈range count, ((ceiling j-ceiling (j+1):ℕ):ℝ)*fallingTicks first shifts j)=
      (receiptWord words 9:ℝ) := by
    rw [←fall,←sum_range_eq_word,Nat.cast_sum]
    simp only [Nat.cast_mul]
  have increases : (∑ j∈range count, ((ceiling (j+1)-ceiling j:ℕ):ℝ))=
      (receiptWord words 10:ℝ) := by
    rw [←rise,←sum_range_eq_word,Nat.cast_sum]
    rfl
  rw [decreases,increases,card_range] at fee
  refine fee.trans ?_
  have polynomial := div_le_div_of_nonneg_right
    (momentBoundAt_le_budget pos moments (Nat.cast_nonneg (α:=ℝ) shift))
    (Nat.cast_nonneg (α:=ℝ) height)
  unfold middleBudget
  linarith only [polynomial]

private theorem suffix_split (fee : ℕ → ℕ) (a b c : ℕ) (last : fee (3200+a+b+c)=0) :
    centeredSuffix (a+b+c) fee =
      (∑ j∈range a, centeredFee (3200+j) (fee (3200+j)) (fee (3200+j+1))) +
      (∑ j∈range b, centeredFee (3200+a+j) (fee (3200+a+j)) (fee (3200+a+j+1))) +
      ∑ j∈range c, centeredFee (3200+a+b+j) (fee (3200+a+b+j)) (fee (3200+a+b+j+1)) := by
  unfold centeredSuffix
  have uncut : (∑ j∈range (a+b+c), centeredFee (3200+j)
      (if j < a+b+c then fee (3200+j) else 0)
      (if j+1 < a+b+c then fee (3200+(j+1)) else 0)) =
      ∑ j∈range (a+b+c), centeredFee (3200+j) (fee (3200+j)) (fee (3200+j+1)) := by
    apply sum_congr rfl
    intro j member
    have live := mem_range.mp member
    rw [ite_eq_left live,←Nat.add_assoc]
    by_cases next : j+1 < a+b+c
    · exact congrArg _ (ite_eq_left next)
    · rw [ite_eq_right next,show 3200+j+1=3200+a+b+c by omega,last]
  rw [uncut,sum_range_add,sum_range_add]
  simp only [Nat.add_assoc]

theorem debit {h a b c low medium exactHead : ℕ} {midCost tailCost : ℝ}
    (head middle tail : ℕ → ℕ)
    (total : h=3200+a+b+c) (boundary : middle b=tail 0) (final : tail c=0)
    (first : lowWord (fun k => if k < 1664 then 0 else fees h (3200+a) b head middle tail k)=low)
    (second : middleWord (fees h (3200+a) b head middle tail)=medium)
    (third : receiptPart 0 a (fun j => centeredFee (3200+j)
      (fees h (3200+a) b head middle tail (3200+j))
      (fees h (3200+a) b head middle tail (3200+j+1)))=exactHead)
    (midPrice : (∑ j∈range b, (centeredFee (3200+a+j) (up (middle j) h)
      (up (middle (j+1)) h):ℝ)) ≤ midCost)
    (tailPrice : (∑ j∈range c, (centeredFee (3200+a+b+j) (up (tail j) h)
      (up (tail (j+1)) h):ℝ)) ≤ tailCost) :
    (centeredDebit h (fees h (3200+a) b head middle tail):ℝ) ≤ low+medium+exactHead+midCost+tailCost := by
  let fee := fees h (3200+a) b head middle tail
  have tailEq (j : ℕ) : fee (3200+a+b+j)=up (tail j) h := by
    unfold fee fees
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show 3200+a+b+j-(3200+a+b)=j by omega]
  have last : fee (3200+a+b+c)=0 := by
    rw [tailEq,final]
    exact Nat.eq_zero_of_le_zero ((ceilDiv_le_iff_le_mul (by omega)).mpr (by simp))
  have midEq (j : ℕ) (jFits : j ≤ b) : fee (3200+a+j)=up (middle j) h := by
    by_cases early : j < b
    · unfold fee fees
      rw [ite_eq_right (by omega),ite_eq_left (by omega),show 3200+a+j-(3200+a)=j by omega]
    · have atTail : j=b := by omega
      rw [atTail,show 3200+a+b=3200+a+b+0 by omega,tailEq,boundary]
  change (centeredDebit h fee:ℝ) ≤ _
  rw [centeredDebit,centeredDebitFrom,first,second,show h-3200=a+b+c by omega,suffix_split _ _ _ _ last]
  have exactPrefix : (∑ j∈range a, centeredFee (3200+j) (fee (3200+j)) (fee (3200+j+1)))=exactHead :=
    (sum_range_eq_word _ _).trans third
  have midTerms :
      (∑ j∈range b, centeredFee (3200+a+j) (fee (3200+a+j)) (fee (3200+a+j+1))) =
      ∑ j∈range b, centeredFee (3200+a+j) (up (middle j) h) (up (middle (j+1)) h) := by
    apply sum_congr rfl
    intro j live
    have within := mem_range.mp live
    rw [Nat.add_assoc (3200+a),midEq _ (by omega),midEq _ (by omega)]
  have tailTerms :
      (∑ j∈range c, centeredFee (3200+a+b+j) (fee (3200+a+b+j)) (fee (3200+a+b+j+1))) =
      ∑ j∈range c, centeredFee (3200+a+b+j) (up (tail j) h) (up (tail (j+1)) h) := by
    apply sum_congr rfl
    intro j _
    rw [Nat.add_assoc (3200+a+b),tailEq,tailEq]
  rw [exactPrefix,midTerms,tailTerms]
  simp only [Nat.cast_add,Nat.cast_sum]
  simpa only [←add_assoc] using
    (add_le_add (add_le_add (le_refl ((low:ℝ)+medium+exactHead)) midPrice) tailPrice)

#print axioms check_row
#print axioms middle_cost
#print axioms debit

end OppermannP2.HalfTerminalFive.SharedBatch
