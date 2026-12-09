import Payment800Join
import Payment800HeadTape
import Payment800TailReceipt

/-! Connect the eight checked canonical head columns and the single reversed
tail to the full-range count. Only the physical sieve inequalities remain as
inputs to this theorem. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open Finset LegendreP2 FourierRadixCertificate
open LegendreP2.FiniteSieve (smallScore)
open LegendreP2.FiniteSieve.SimdReciprocal (allBins)
open LegendreP2.Joint.PrimeSegments (recorded scoreAt)
open HalfJoint (localFee)
open HalfTerminalFive (TentCountAt)
open SievePointwise (halfSupport)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

private theorem sumFiltered {α : Type} (test : α → Bool) (f : α → ℕ) (xs : List α) :
    (xs.map (fun a => if test a then f a else 0)).sum = ((xs.filter test).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases passed : test a with
    | false =>
      have failed : ¬test a := by simp [passed]
      simp only [List.map_cons,List.sum_cons,passed,Bool.false_eq_true,ite_false,zero_add,
        List.filter_cons_of_neg failed,ih]
    | true =>
      have valid : test a := by simp [passed]
      simp only [List.map_cons,List.sum_cons,passed,ite_true,List.filter_cons_of_pos valid,ih]

private theorem lowBankNumeratorTape (head : ℕ→ℕ) :
    (∑ j∈range 1024,lowBankTerm head j) = (∑ j∈range 1024,head (1792+j)*lowRate j) := by
  rw [lowBankTerm_eq_entries]
  calc
    _ = (allBins.map (fun bin => if lowSelected bin then head bin.score*bin.mass else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro bin _
      by_cases inside : 1792 ≤ bin.score ∧ bin.score < 2816
      · simp only [lowBankEntry,lowSelected,ite_eq_left inside,decide_eq_true inside,ite_true]
      · simp only [lowBankEntry,lowSelected,ite_eq_right inside,
          decide_eq_false_iff_not.mpr inside,Bool.false_eq_true,ite_false]
    _ = (lowPairs.map (fun bin => head bin.1*bin.2)).sum := by
      rw [sumFiltered]
      simp only [lowPairs,List.map_map,Function.comp_def]
    _ = _ := by
      rw [lowRatesMatch,List.map_map]
      exact listSum_eq _ _

private theorem middlePaid {j : ℕ} (inside : j<96) : (recorded j).upper=middleRate j := by
  have eq := congrArg (fun xs : List ℕ => xs[j]?) middleRatesMatch
  simpa only [List.getElem?_map,List.getElem?_range inside,Option.map_some,Option.some.injEq] using eq

private theorem bankTape_eq (chord side : ℕ) :
    bankTape (headWord chord side) = rawBankNumerator (headAt chord side) := by
  let value := readDigit (headPage (headWord chord side) firstScore 1408) 160
  have address {j : ℕ} (live : j<1408) : value j=headAt chord side (firstScore+j) := by
    unfold value headAt
    rw [headPage_at le_rfl live]
  change ((List.range 1024).map fun j => value j*lowRate j).sum+
      ((List.range 96).map fun j => HalfTerminalQuadratic.fourFees value (1024+4*j)*middleRate j).sum = _
  rw [rawBankNumerator,lowBankNumeratorTape,listSum_eq,listSum_eq]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro j hj
    exact congrArg (fun n => n*lowRate j) (address ((mem_range.mp hj).trans (by decide)))
  · apply sum_congr rfl
    intro j hj
    have live := mem_range.mp hj
    unfold middleBankTerm scoreAt HalfTerminalQuadratic.fourFees
    rw [middlePaid live,address (by omega : 1024+4*j < 1408),
      address (by omega : 1024+4*j+1 < 1408),address (by omega : 1024+4*j+2 < 1408),
      address (by omega : 1024+4*j+3 < 1408)]
    have start : firstScore+(1024+4*j)=2816+4*j := by unfold firstScore; omega
    have addr (d : ℕ) : firstScore+(1024+4*j+d)=2816+4*j+d := by omega
    rw [start,addr 1,addr 2,addr 3]

private theorem centeredTape_eq_head (chord side : ℕ) :
    centeredTape (headWord chord side)=centeredHead headSplit (headAt chord side) := by
  rw [centeredTape_eq]
  rfl

private theorem endpointPaid {chord side : ℕ} (live : chord<4) (endPoint : side<2) :
    endpointCost800 (headAt chord side) ≤ headCostCap chord side := by
  have paid := headTapePaid live endPoint
  unfold headCostTape at paid
  rw [bankTape_eq,centeredTape_eq_head] at paid
  exact (endpointCost800_ofNumerator le_rfl le_rfl).trans paid

private theorem chordAt_live (i : ℕ) : chordAt i<4 := by unfold chordAt; split_ifs <;> decide

theorem leftPaid (i : ℕ) :
    endpointCost800 (headAt (chordAt i) 0) ≤ (fixedRowBill i).headFirst := by
  apply (endpointPaid (chordAt_live i) (by decide)).trans
  unfold chordAt fixedRowBill
  split_ifs <;> rfl

theorem rightPaid (i : ℕ) :
    endpointCost800 (headAt (chordAt i) 1) ≤ (fixedRowBill i).headLast := by
  apply (endpointPaid (chordAt_live i) (by decide)).trans
  unfold chordAt fixedRowBill
  split_ifs <;> rfl

theorem tailVariationPaid :
    allTailVariation tailSupport tailFallUpper tailRiseUpper (tailAt tailWord) ≤ tailVariationReceipt := by
  refine le_trans (le_of_eq ?_) tailVolumeTapePaid
  unfold allTailVariation
  apply sum_congr rfl
  intro j hj
  have live := mem_range.mp hj
  unfold tailWordAt directionalVariation
  rw [ite_eq_left live]
  simp only [tailFallUpper,Nat.mul_one]
  rw [show tailRiseUpper=22727273 by decide]
  by_cases next : j+1<tailSupport
  · rw [ite_eq_left next]
  · have zero : tailAt tailWord (j+1)=0 := by
      unfold tailAt reverseTailAt
      exact ite_eq_right next
    rw [ite_eq_right next,zero]

theorem actualTailCarryFree :
    pack 1 16 (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j)))*
      pack 1 16 (reversedWords tailSupport (tailAt tailWord))<2^128 :=
  tailCarryFreeOfMax800 (fun _ live=>(tailPeakPaid live).trans (by decide))

theorem variationPaid (i : ℕ) :
    allTailVariation tailSupport tailFallUpper tailRiseUpper (tailAt tailWord)+
      headEdge headSplit tailFallUpper tailRiseUpper tailPeak
        (headAt (chordAt i) 0) (headAt (chordAt i) 1) ≤ (fixedRowBill i).variation := by
  refine (Nat.add_le_add_right tailVariationPaid _).trans ?_
  unfold chordAt fixedRowBill
  split_ifs <;> decide +kernel

theorem countFromConcretePayments800 {n : ℕ}
    (start : 2^524 ≤ n^2+2*n) (finish : n^2+2*n < 2^800)
    (rough : ∀ i ≤ maxRow, InFiniteScore (rowLo i) (rowHeight i) n → ∀ a, a=n^2 ∨ a=n*(n+1) →
      (baseAmount:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n*
        ∑ m∈halfSupport n a ((2:ℝ)^14),HalfGreaves.peakWeight n a m)
    (quote : ∀ i ≤ maxRow, InFiniteScore (rowLo i) (rowHeight i) n →
      ∀ {a p : ℕ}, a=n^2 ∨ a=n*(n+1) → p.Prime → 2^14 ≤ p →
      (p:ℝ) < Cutpoints.edge (rowHeight i) →
      (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*
        localFee n a p (2^14:ℕ) (2*rowHeight i:ℕ) (rowHeight i)/(rowHeight i) ≤
        fee (fixedRowBill i).first ((fixedRowBill i).first+(fixedRowBill i).steps)
          (headAt (chordAt i) 0) (headAt (chordAt i) 1) (tailAt tailWord) i (smallScore p)) :
    TentCountAt fixedCountDivisor n :=
  countFromFixedStagePayments start finish actualTailWord actualTailCarryFree
    (fun _ live=>tailPeakPaid live) (fun i _=>leftPaid i) (fun i _=>rightPaid i)
    (fun i _=>variationPaid i) rough quote

#print axioms countFromConcretePayments800

end OppermannP2.FiniteFeeChord.Zero800.Fixed
