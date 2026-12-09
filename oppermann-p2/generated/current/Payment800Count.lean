import Payment800Fixed
import SharedZeroWords
import PromotedCountBound
import OppermannP2.HalfTerminalFiveCenteredCost

/-! A zero-trim integer budget controls both open half intervals. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open Finset LegendreP2
open LegendreP2.Elementary (up)
open LegendreP2.FiniteSieve (smallScore)
open LegendreP2.MarkBuckets (bucket)
open HalfJoint (grossWord squareWordsOdd localFee)
open HalfTerminalFive (TentCountAt)
open SievePointwise (halfSupport)

private theorem rowHeightEq (i : ℕ) : paymentHeight i=rowHeight i := by
  unfold paymentHeight rowHeight rowLo
  omega

theorem zeroSquare_eq {i : ℕ} (inside : i ≤ maxRow) :
    squareWordsOdd (rowLo i) (rowHeight i) 14 (rowHeight i) Grid.Q =
      zeroSquareWords (rowHeight i) := by
  have saving : 50 ≤ (rowLo i-1)/128-HalfGreaves.cubeExponent (rowHeight i) := by
    unfold HalfGreaves.cubeExponent up
    simp only [rowHeight,rowLo] at *
    omega
  have rebate : 3*rowHeight i-2*rowHeight i=rowHeight i := by omega
  unfold squareWordsOdd zeroSquareWords squareDenominator squareNumerator
  rw [min_eq_left saving,rebate,Nat.sub_self,Nat.sub_zero]

theorem zeroGrossWord (i : ℕ) : grossWord baseAmount (rowHeight i) (rowHeight i)=baseAmount := by
  have positive : 0 < rowHeight i := by unfold rowHeight rowLo; omega
  have rebate : 3*rowHeight i-2*rowHeight i=rowHeight i := by omega
  unfold grossWord
  rw [rebate,Nat.mul_div_left _ positive]

theorem rowCountOfZeroPayment {i n debit reserve divisor : ℕ} (inside : i ≤ maxRow)
    (rowHyp : InFiniteScore (rowLo i) (rowHeight i) n)
    (reservePositive : 0 < reserve) (countPaid : 2*Grid.Q ≤ divisor*reserve)
    (rough : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (baseAmount:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n *
        ∑ m∈halfSupport n a ((2:ℝ)^14),HalfGreaves.peakWeight n a m)
    (marks : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Grid.Q:ℝ)/HalfJoint.width n *
        (∑ m∈halfSupport n a ((2:ℝ)^14),
          HalfGreaves.peakWeight n a m*LegendreP2.Joint.marked (2*rowHeight i:ℕ) (rowHeight i) m)/
        rowHeight i ≤ debit)
    (paid : debit+zeroSquareWords (paymentHeight i)+reserve ≤ baseAmount) :
    TentCountAt divisor n := by
  have lower : 33536 ≤ rowLo i := by unfold rowLo; omega
  have large : 511 ≤ n := by
    by_contra! small
    have widthBound := Nat.pow_le_pow_left (show n+1 ≤ (2:ℕ)^9 by omega) 128
    rw [←pow_mul] at widthBound
    have firstBound : (2:ℕ)^33536 ≤ 2^rowLo i := Nat.pow_le_pow_right (by decide) lower
    have gap : (2:ℕ)^1152 < 2^33536 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact (not_le_of_gt gap) (firstBound.trans (rowHyp.1.trans widthBound))
  have hPos : 0 < rowHeight i := by unfold rowHeight rowLo; omega
  have rebate : 3*rowHeight i-2*rowHeight i=rowHeight i := by omega
  have paidRow : debit+squareWordsOdd (rowLo i) (rowHeight i) 14 (rowHeight i) Grid.Q+reserve ≤
      grossWord baseAmount (rowHeight i) (rowHeight i) := by
    simpa only [zeroSquare_eq inside,zeroGrossWord,rowHeightEq] using paid
  have counts := HalfJoint.scaled_counts_of_row_words_odd (bits:=14) large (by omega)
    (by unfold rowHeight; omega) (by decide) hPos le_rfl (by omega) (by omega)
    rowHyp rough marks paidRow
  rw [rebate] at counts
  apply HalfTerminalFive.TentCountAt.of_scaled (Nat.mul_pos reservePositive hPos)
    (Nat.mul_le_mul_right (rowHeight i) countPaid) counts

theorem countOfZeroQuote {i n debit reserve divisor : ℕ} {prices : ℕ→ℕ}
    (inside : i ≤ maxRow) (rowHyp : InFiniteScore (rowLo i) (rowHeight i) n)
    (reservePositive : 0 < reserve) (countPaid : 2*Grid.Q ≤ divisor*reserve)
    (rough : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (baseAmount:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n*
        ∑ m∈halfSupport n a ((2:ℝ)^14),HalfGreaves.peakWeight n a m)
    (quote : ∀ {a p : ℕ}, a=n^2 ∨ a=n*(n+1) → p.Prime → 2^14 ≤ p →
      (p:ℝ) < Cutpoints.edge (rowHeight i) →
      (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*
        localFee n a p (2^14:ℕ) (2*rowHeight i:ℕ) (rowHeight i)/(rowHeight i) ≤
        prices (smallScore p))
    (feeMass : (∑ p∈bucket 1792 (rowHeight i),(prices (smallScore p):ℝ)/p) ≤ debit)
    (paid : debit+zeroSquareWords (paymentHeight i)+reserve ≤ baseAmount) :
    TentCountAt divisor n := by
  refine rowCountOfZeroPayment inside rowHyp reservePositive countPaid rough ?_ paid
  intro a side
  have mark := HalfTerminalFive.marked_readout_prime_sum_at_bits (bits:=14) prices
    (fun _ hm=>(Nat.zero_le a).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
    (fun _ prime cut live=>quote side prime cut live)
  exact mark.trans feeMass

theorem zeroPaymentRow {n : ℕ} (start : 2^524 ≤ n^2+2*n) (finish : n^2+2*n < 2^800) :
    ∃ i ≤ maxRow, InFiniteScore (rowLo i) (rowHeight i) n := by
  let v := (n+1)^128
  let s := Nat.log2 v
  let i := min 551 ((s-33536)/32)
  have square : (n+1)^2=n^2+2*n+1 := by ring
  have lo : (2:ℕ)^524 ≤ (n+1)^2 := by rw [square]; exact start.trans (Nat.le_succ _)
  have hi : (n+1)^2 ≤ (2:ℕ)^800 := by rw [square]; exact Nat.succ_le_of_lt finish
  have lower := Nat.pow_le_pow_left lo 64
  have upper := Nat.pow_le_pow_left hi 64
  rw [←pow_mul,←pow_mul,show 524*64=33536 by decide,show 2*64=128 by decide] at lower
  rw [←pow_mul,←pow_mul,show 800*64=51200 by decide,show 2*64=128 by decide] at upper
  have positive : 0 < v := by dsimp [v]; positivity
  have first : 33536 ≤ s := (Nat.le_log2 positive.ne').mpr lower
  refine ⟨i,min_le_left ..,?_,?_⟩
  · have rowStart : rowLo i ≤ s := by
      have step := Nat.mul_le_mul_left 32 (min_le_right 551 ((s-33536)/32))
      have floor := Nat.div_mul_le_self (s-33536) 32
      rw [Nat.mul_comm] at floor
      unfold rowLo i
      omega
    exact (Nat.pow_le_pow_right (by decide) rowStart).trans (Nat.log2_self_le positive.ne')
  · by_cases rightmost : i=551
    · have eq : rowHeight i=51200 := by rw [rightmost]; rfl
      rw [eq]
      exact upper
    · have whereAt : i=(s-33536)/32 := by unfold i at *; omega
      have rowEnd : s+1 ≤ rowHeight i := by rw [rowHeight,rowLo,whereAt]; omega
      exact (Nat.lt_log2_self).le.trans (Nat.pow_le_pow_right (by decide) rowEnd)

#print axioms countOfZeroQuote
#print axioms zeroPaymentRow

end OppermannP2.FiniteFeeChord.Zero800
