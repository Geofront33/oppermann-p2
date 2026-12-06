import OppermannP2.HalfTerminalFiveEarlyBudget
import OppermannP2.HalfTerminalFiveEarlyCounts
import OppermannP2.HalfTerminalFiveUniformCost
import OppermannP2.HalfTerminalFiveQuoteBlock

/-! Rows below the first five-column checkpoint read only the initial
hard sieve. The same check compares a batch of its lanes with a fee tape. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Elementary (up)
open Cutpoints (edge)
open HalfJoint («width» localFee)
open UniformCost (FeeTape)

noncomputable abbrev hardSeedPositive : ℕ := HalfTerminalQuadratic.HardReplay.Through1664.output.a

def checkSeedBlock (word : ℕ) (fees : FeeTape) (Y first count : ℕ) : Bool :=
  (List.range count).all fun i => decide ((Y-(first+i))*digit word i ≤ fees.fee (first+i)*Y)

private theorem seedFee_le_of_digits {anchor Y first count hard : ℕ} {tape : FeeTape}
    (digits : ∀ i < count, digit hard i = hardReference anchor (first+i))
    (check : checkSeedBlock hard tape Y first count = true)
    (live : 0 < Y) {k : ℕ} (start : first ≤ k) (endCell : k < first+count) :
    seedFee anchor Y k ≤ tape.fee k := by
  have iFit : k-first < count := by omega
  have word := (List.all_eq_true.mp check) (k-first) (List.mem_range.mpr iFit)
  simp only [decide_eq_true_eq,digits _ iFit,Nat.add_sub_of_le start] at word
  unfold seedFee up
  apply (ceilDiv_le_iff_le_mul live).mpr
  simpa only [Nat.mul_comm Y (tape.fee k)] using word

theorem seedFee_le_of_block {anchor Y first count hard : ℕ} {tape : FeeTape}
    (sliced : affineWindow hardSeedPositive (referenceAddress anchor first) count = hard)
    (check : checkSeedBlock hard tape Y first count = true)
    (live : 0 < Y) {k : ℕ} (start : first ≤ k) (endCell : k < first+count) :
    seedFee anchor Y k ≤ tape.fee k := by
  apply seedFee_le_of_digits _ check live start endCell
  intro i ilt
  rw [←sliced,digit_affineWindow ilt,hardReference]
  congr 1
  unfold referenceAddress
  omega

theorem seedFee_le_of_shared_block {anchor Y first count bank startAddr bankLength offset : ℕ}
    {tape : FeeTape} (sliced : affineWindow hardSeedPositive startAddr bankLength = bank)
    (aligned : startAddr+offset=referenceAddress anchor first)
    (within : offset+count≤bankLength)
    (check : checkSeedBlock (affineWindow bank offset count) tape Y first count = true)
    (live : 0 < Y) {k : ℕ} (start : first ≤ k) (endCell : k < first+count) :
    seedFee anchor Y k ≤ tape.fee k := by
  apply seedFee_le_of_digits _ check live start endCell
  intro i ilt
  rw [digit_affineWindow ilt,←sliced,digit_affineWindow (by omega : offset+i < bankLength),
    ←Nat.add_assoc,aligned,hardReference]
  congr 1
  unfold referenceAddress
  omega

theorem holdsAcross {lo mid hi : ℕ} (left : ∀ {n}, InFiniteScore lo mid n → HoldsAt n)
    (right : ∀ {n}, InFiniteScore mid hi n → HoldsAt n) {n}
    (band : InFiniteScore lo hi n) : HoldsAt n := by
  by_cases first : (n+1)^128≤2^mid
  · exact left ⟨band.1,first⟩
  · exact right ⟨(lt_of_not_ge first).le,band.2⟩

private theorem early_n_large {lo hi n : ℕ} (lower : 3328 ≤ lo) (band : InFiniteScore lo hi n) :
    511 ≤ n := by
  by_contra! small
  have pos : n+1 ≤ 2^9 := by omega
  have m := band.1.trans (Nat.pow_le_pow_left pos 128)
  rw [←pow_mul] at m
  have levels := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp m
  omega

theorem seed_quote {lo hi n A p : ℕ}
    (lower : 3328 ≤ lo) (upper : hi ≤ 4992) (span : hi ≤ lo+128) (band : InFiniteScore lo hi n)
    (prime : p.Prime) (cut : 8192 ≤ p) (atMost : (p:ℝ) < edge (hi-416:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤
      seedFee (lo-1) (hi-416) (smallScore p) := by
  have bound := early_n_large lower band
  have active := (BuchstabTwoCut.score_lt_edge prime).mpr atMost
  have order : lo≤hi := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (band.1.trans band.2)
  apply quote_seed_at_shifted_anchor bound (by omega) (by omega) (by omega) band prime cut atMost
  unfold referenceAddress HalfTerminalQuadratic.terminalHigh
  omega

theorem scaledCountAt_of_seed_debits {n lo hi R₂ R₃ count₂ cost reserve : ℕ} (lower : 3328 ≤ lo)
    (order : lo ≤ hi) (upper : hi ≤ 4992) (span : hi ≤ lo+128) (band : InFiniteScore lo hi n)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((PrimeSquareDensity.smallPrimes 8192 R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (tape : FeeTape)
    (quoteBounds : ∀ k, 1664 ≤ k → k < hi-416 → seedFee (lo-1) (hi-416) k ≤ tape.fee k)
    (checkedCost : centeredDebit (max 3200 (hi-416)) tape.fee ≤ cost)
    (room : cost+earlyRepeatedWord lo hi count₂ (earlyWheelCount R₃)+reserve ≤
      HalfJoint.grossWord (baseWord (lo-1)) hi (hi-416)) :
    ScaledTentCountAt reserve (hi-416) (earlyRebate hi) n := by
  refine scaledCountAt_of_early_repeated_debits lower order band ?_ cubeRoot fourthRoot pairs
    (early_wheel_prime_count _) (earlyCofactors _) (fun _ _ _ hm _ => early_cofactor_of_support hm)
    (early_cofactor_count _) ?_ room
  · intro A _
    have bound := early_n_large lower band
    exact @half_window_hard_of_width_score (n:=n) (A:=A) (lower:=lo-1) (by omega)
      (by simpa only [halfRadius] using half_length_score bound (by omega : 1 ≤ lo) band.1)
  · intro A side
    have mark := marked_readout_of_envelope (J:=2*hi) (Y:=hi-416) (Q:=Grid.Q)
      (top:=max 3200 (hi-416)) (le_max_left ..) (le_max_right ..)
      (seedFee (lo-1) (hi-416)) tape.fee quoteBounds
      (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
      (fun _ ppr cut atMost => seed_quote lower upper span band ppr cut atMost)
    exact mark.trans (by exact_mod_cast checkedCost)

theorem countAt_of_early_seed_debits {n lo hi R₂ R₃ count₂ cost reserve divisor : ℕ} (lower : 3328 ≤ lo)
    (order : lo ≤ hi) (upper : hi ≤ 4992) (span : hi ≤ lo+128) (band : InFiniteScore lo hi n)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((PrimeSquareDensity.smallPrimes 8192 R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (tape : FeeTape)
    (quoteBounds : ∀ k, 1664 ≤ k → k < hi-416 → seedFee (lo-1) (hi-416) k ≤ tape.fee k)
    (checkedCost : centeredDebit (max 3200 (hi-416)) tape.fee ≤ cost)
    (room : cost+earlyRepeatedWord lo hi count₂ (earlyWheelCount R₃)+reserve ≤
      HalfJoint.grossWord (baseWord (lo-1)) hi (hi-416))
    (pos : 0 < reserve*(hi-416)) (ratio : 2*Grid.Q*(hi-1248) ≤ divisor*reserve*(hi-416)) :
    TentCountAt divisor n :=
  TentCountAt.of_scaled pos ratio
    (scaledCountAt_of_seed_debits lower order upper span band cubeRoot fourthRoot pairs tape
      quoteBounds checkedCost room)

theorem holdsAt_of_seed_debits {n lo hi R₂ R₃ count₂ cost : ℕ} (lower : 3328 ≤ lo)
    (order : lo ≤ hi) (upper : hi ≤ 4992) (span : hi ≤ lo+128) (band : InFiniteScore lo hi n)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (pairs : ((PrimeSquareDensity.smallPrimes 8192 R₂).card:ℝ) ≤ (count₂:ℝ)/1001)
    (tape : FeeTape)
    (quoteBounds : ∀ k, 1664 ≤ k → k < hi-416 → seedFee (lo-1) (hi-416) k ≤ tape.fee k)
    (checkedCost : centeredDebit (max 3200 (hi-416)) tape.fee ≤ cost)
    (positive : cost+earlyRepeatedWord lo hi count₂ (earlyWheelCount R₃) <
      HalfJoint.grossWord (baseWord (lo-1)) hi (hi-416)) :
    HoldsAt n := by
  have count := scaledCountAt_of_seed_debits (reserve:=1) lower order upper span band cubeRoot fourthRoot
    pairs tape quoteBounds checkedCost positive
  have widthPos : 0 < 2*halfRadius n := by
    have large := early_n_large lower band
    unfold halfRadius
    omega
  exact count.holdsAt (by
    simpa only [one_mul] using Nat.mul_pos widthPos (show 0 < hi-416 by omega))

#print axioms seedFee_le_of_block
#print axioms seedFee_le_of_shared_block
#print axioms seed_quote
#print axioms countAt_of_early_seed_debits
#print axioms holdsAt_of_seed_debits

end OppermannP2.HalfTerminalFive
