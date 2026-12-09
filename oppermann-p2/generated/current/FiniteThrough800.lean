import StoppedFinite524
import Fixed800Verified
import OppermannP2.InitialWideFrontier
import OppermannP2.Finite
import OppermannP2.HalfTerminalFiveEarlyBudget

namespace OppermannP2.FiniteThrough800

open HalfTerminalFive

set_option exponentiation.threshold 45000

private theorem finiteScore {n : ℕ}
    (lower : 2 ^ 78 ≤ n ^ 2 + 2 * n)
    (upper : n ^ 2 + 2 * n < 2 ^ 524) : InFiniteScore 4992 33536 n := by
  have square : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have powLower : (2 : ℕ) ^ 78 ≤ (n + 1) ^ 2 := by
    rw [square]
    exact lower.trans (Nat.le_succ _)
  have powUpper : (n + 1) ^ 2 ≤ (2 : ℕ) ^ 524 := by
    rwa [square, Nat.succ_le_iff]
  constructor
  · have score := Nat.pow_le_pow_left powLower 64
    rw [← pow_mul, ← pow_mul] at score
    exact score
  · have score := Nat.pow_le_pow_left powUpper 64
    rw [← pow_mul, ← pow_mul] at score
    exact score

private theorem holdsAtOfCount {n divisor : ℕ} (start : 2 ≤ n)
    (count : TentCountAt divisor n) : HoldsAt n := by
  classical
  have radiusPositive : 0 < 2 * halfRadius n := by unfold halfRadius; omega
  have witness {a b : ℕ} (lower : 2 * halfRadius n ≤ divisor * ((Finset.Ioo a b).filter IsP2).card) :
      ∃ m : ℕ, a < m ∧ m < b ∧ IsP2 m := by
    have positive : 0 < ((Finset.Ioo a b).filter IsP2).card := Nat.pos_of_ne_zero fun zero => by
      rw [zero, Nat.mul_zero] at lower
      omega
    obtain ⟨m, member⟩ := Finset.card_pos.mp positive
    obtain ⟨inside, p2⟩ := Finset.mem_filter.mp member
    obtain ⟨left, right⟩ := Finset.mem_Ioo.mp inside
    exact ⟨m, left, right, p2⟩
  exact ⟨witness count.1, witness count.2⟩

/-- Join the initial certificate and the two actual finite counts to a high range. -/
theorem join_counts {divisor : ℕ}
    (tail : ∀ {n : ℕ}, 2^800 ≤ n^2+2*n → HoldsAt n)
    (finiteThrough524 : ∀ {n : ℕ}, InFiniteScore 4992 33536 n → TentCountAt 3421467 n)
    (count524To800 : ∀ {n : ℕ}, 2 ^ 524 ≤ n ^ 2 + 2 * n → n ^ 2 + 2 * n < 2 ^ 800 →
      TentCountAt divisor n) : Target := by
  intro n start
  by_cases initial : n ^ 2 + 2 * n < 2 ^ 78
  · have square : (n + 1) ^ 2 ≤ (2 : ℕ) ^ 78 := calc
      (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      _ ≤ 2 ^ 78 := Nat.succ_le_of_lt initial
    have bounded : n + 1 ≤ (2 : ℕ) ^ 39 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      simpa only [← pow_mul] using square
    have within : n ≤ 549755813888 := by
      norm_num at bounded
      omega
    exact InitialCertificate.through549755813888 start within
  by_cases below524 : n ^ 2 + 2 * n < 2 ^ 524
  · exact holdsAtOfCount start (finiteThrough524 (finiteScore (le_of_not_gt initial) below524))
  by_cases below800 : n ^ 2 + 2 * n < 2 ^ 800
  · exact holdsAtOfCount start (count524To800 (le_of_not_gt below524) below800)
  exact tail (le_of_not_gt below800)

theorem join (tail : ∀ {n : ℕ}, 2^800 ≤ n^2+2*n → HoldsAt n) : Target :=
  join_counts tail
    (@CoupledLattice.Packed.StoppedFinite524.counts)
    (@FiniteFeeChord.Zero800.Fixed.count524To800)

#print axioms join

end OppermannP2.FiniteThrough800
