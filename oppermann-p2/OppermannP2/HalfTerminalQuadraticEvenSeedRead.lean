import OppermannP2.HalfTerminalQuadraticHardPagesData
import OppermannP2.HalfTerminalQuadraticExactRead

/-! Direct checked fees using the hard seed of the first narrow row. -/

namespace OppermannP2.HalfTerminalQuadratic.EvenSeed

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints
open HalfJoint (localFee width)
open Greaves (score)
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open private score_members fee_buckets from OppermannP2.HalfTerminalQuadraticRowCost

set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 35000

noncomputable def seedWords : TerminalWords := TerminalWords.seed HardReplay.cachedPages.table

def evenOffset (lo k : ℕ) : ℕ := (33536-lo+(k+1))%2

noncomputable def quote (lo hi k : ℕ) : ℕ := roundedOffer seedWords lo hi k (evenOffset lo k)

theorem seed_quote_sound {n A lo hi p : ℕ} (large : 2^60≤n) (fit : lo≤33536)
    (lower : lo≤hi) (room : 472<hi) (row : InFiniteScore lo hi n)
    (prime : p.Prime) (roughPrime : 5793≤p) (last : (p:ℝ)<edge ((hi-472:ℕ):ℝ))
    (readable : feeAddress lo (smallScore p) (evenOffset lo (smallScore p)) ≤ terminalHigh)
    (rough : ((2*hi:ℕ):ℝ)-2*(hi-472:ℕ) ≤ score 5793) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤
      quote lo hi (smallScore p) := by
  let w : ℕ→ℝ := fun _ => 0
  have actual : seedWords.Sound Grid.Q n A lo 0 true ((5793:ℕ).primesBelow) ∅ w :=
    TerminalWords.seed_sound w HardReplay.cachedPages.table
      (fun c=>HardReplay.cached_hard HardReplay.pages_checked large fit row c)
  apply fee_of_terminal_words (B:=∅) (w:=w) (Y:=hi-472) (J:=2*hi) (Q:=Grid.Q) (z:=5793)
    (by decide) (by omega) prime roughPrime last (Nat.zero_le _)
    (by unfold feeAddress; omega) readable (by omega) rough (fun q h=>False.elim (Finset.notMem_empty q h)) actual
  exact readCharge_rounded lower fit room (smallScore p) (evenOffset lo (smallScore p))

theorem first_narrow_seed_fee {n A p : ℕ} (row : InFiniteScore 30812 30813 n)
    (prime : p.Prime) (lower : 1600 ≤ smallScore p) (upper : smallScore p < 30341) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
      quote 30812 30813 (smallScore p) := by
  have large : 2^60≤n := by
    by_contra! small
    have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
    rw [←pow_mul] at h
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) (by decide : 60*128<30812)))
      (row.1.trans h)
  have roughPrime : 5793≤p := by
    by_contra! small
    have high : p^128 ≤ (5792:ℕ)^128 := Nat.pow_le_pow_left (by omega) _
    have low : 2^1600 ≤ p^128 := (Nat.le_log2 (pow_ne_zero 128 prime.ne_zero)).mp lower
    exact (not_le_of_gt (by decide +kernel : (5792:ℕ)^128<2^1600)) (low.trans high)
  have last : (p:ℝ)<edge (30341:ℕ) := (BuchstabTwoCut.score_lt_edge prime).mp upper
  have readable : feeAddress 30812 (smallScore p) (evenOffset 30812 (smallScore p)) ≤ terminalHigh := by
    unfold feeAddress evenOffset terminalHigh
    omega
  have rough : (944:ℝ) ≤ score 5793 := by
    have h := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤5793)
    rw [HalfGreaves.score_pow_two] at h
    norm_num at h
    exact (by norm_num : (944:ℝ) ≤ 1024).trans h
  have result := seed_quote_sound (A:=A) large (by decide) (by decide) (by decide) row prime roughPrime last readable
    (by norm_num; exact rough)
  simpa only [Nat.reduceMul,Nat.reduceSub] using result

theorem first_narrow_tail_fee {n A p : ℕ} (row : InFiniteScore 30812 30813 n)
    (prime : p.Prime) (lower : 27559 ≤ smallScore p) (upper : smallScore p < 30341) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
      quote 30812 30813 (smallScore p) :=
  first_narrow_seed_fee row prime ((by decide : 1600 ≤ 27559).trans lower) upper

private noncomputable def headDebit : ℕ :=
  ∑ i∈range 2,up (quote 30812 30813 (1600+i)*(Greaves.Bank.numbers (1600+i) (1600+i+1)).2) (2^70)

theorem checked_head_debit : headDebit = 832695128 := by decide +kernel

theorem first_narrow_head_debit {n A : ℕ} (row : InFiniteScore 30812 30813 n) :
    (∑ p∈bucket 1600 1602,
      (Grid.Q:ℝ)/width n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤ 832695128 := by
  calc
    _ ≤ ∑ p∈bucket 1600 1602,(quote 30812 30813 (smallScore p):ℝ)/p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨prime,lo,hi⟩ := score_members.mp hp
      have cost := first_narrow_seed_fee (A:=A) row prime lo (hi.trans (by decide : 1602<30341))
      apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
      convert cost using 1
      ring
    _ ≤ (headDebit:ℝ) := by
      rw [show (1602:ℕ)=1600+2 by decide,fee_buckets,headDebit,Nat.cast_sum]
      apply sum_le_sum
      intro i hi
      have room : 1600+i<2816 := by have := mem_range.mp hi; omega
      have mass := bank_mass_sound room
      have division : (∑ p∈bucket (1600+i) (1600+i+1),(1:ℝ)/p) ≤
          ((Greaves.Bank.numbers (1600+i) (1600+i+1)).2:ℝ)/(2:ℝ)^70 :=
        (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact mass)
      refine (mul_le_mul_of_nonneg_left division (Nat.cast_nonneg _)).trans ?_
      have rounded := up_real (quote 30812 30813 (1600+i)*(Greaves.Bank.numbers (1600+i) (1600+i+1)).2)
        (2^70) (by decide)
      rw [Nat.cast_mul,show (((2:ℕ)^70:ℕ):ℝ)=(2:ℝ)^70 by norm_num,mul_div_assoc] at rounded
      exact rounded
    _ = _ := by rw [checked_head_debit,Nat.cast_ofNat]

#print axioms seed_quote_sound
#print axioms first_narrow_tail_fee
#print axioms first_narrow_head_debit

end OppermannP2.HalfTerminalQuadratic.EvenSeed
