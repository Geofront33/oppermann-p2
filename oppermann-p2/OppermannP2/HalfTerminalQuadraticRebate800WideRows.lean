import OppermannP2.HalfTerminalQuadraticRebate800Budget

/-! The rebate-800 row argument uses readable addresses for the actual quotes,
so a score interval can be wider when those addresses still fit. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Cutpoints (edge)
open Rebate800Schedule (count State level recordedStage)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

def square (lo : ℕ) : ℕ := if lo < 30812 then 20700001 else 19810001

theorem square_bound {n lo hi : ℕ} (lower : 29504 ≤ lo) (order : lo ≤ hi)
    (upper : hi ≤ 31296) (large : 511 ≤ n) (band : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-400
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ square lo := by
  unfold square
  split_ifs with early
  · simpa only [Nat.cast_ofNat,show (20700000:ℝ)+1=20700001 by norm_num] using
      square_loss_of_floor_trim (trim:=400) (denominator:=29104) (budget:=20700000)
        large lower order upper band (by decide) (by decide) (by omega) (by norm_num [Grid.Q])
  · simpa only [Nat.cast_ofNat,show (19810000:ℝ)+1=19810001 by norm_num] using
      square_loss_of_floor_trim (trim:=400) (denominator:=30412) (budget:=19810000)
        large lower order upper band (by decide) (by decide) (by omega) (by norm_num [Grid.Q])

theorem quote_of_readable {n A lo hi slot p offset fee : ℕ} {words : TerminalWords}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31296)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < edge (hi-400:ℕ))
    (slotFits : slot ≤ count) (before : level (recordedStage slot) ≤ smallScore p)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (physical : State n A lo slot words)
    (offer : rawOffer words (feeAddress lo (smallScore p) offset) (hi-lo+offset) ≤ ((hi-400)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*hi:ℕ) (hi-400:ℕ)/(hi-400:ℕ) ≤ fee := by
  have bound := (Rebate800Schedule.recordedStage_le slot).trans slotFits
  have marked q (included : q ∈ Rebate800Schedule.markedAt (recordedStage slot)) :=
    Rebate800Schedule.marks_at bound included
  unfold State at physical
  rw [Rebate800Schedule.priorAt_zero] at physical
  exact Rebate.quote_of_readable_words lower order (by omega) (by decide) prime roughPrime last before
    (Rebate800Schedule.level_bound bound) readable (fun q included => marked q included) physical
    (Rebate.rounded_le_of_raw (by omega) offer)

/-- The same physical sieve and centering argument closes any row once its
actual quotes are readable and its total integer debit fits the gross amount. -/
theorem holdsAt_of_row {n lo hi cost : ℕ} (lower : 29504 ≤ lo) (order : lo ≤ hi)
    (upper : hi ≤ 31296) (band : InFiniteScore lo hi n)
    (fees : ℕ → ℕ) (budget : centeredMarkingWord (hi-400) fees ≤ cost)
    (positive : cost + square lo < grossWord (baseWord lo) hi (hi-400))
    (read : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ k, 1600 ≤ k → k < hi-400 →
      ∃ slot offset words, slot ≤ count ∧ level (recordedStage slot) ≤ k ∧
        feeAddress lo k offset ≤ terminalHigh ∧ State n A lo slot words ∧
        rawOffer words (feeAddress lo k offset) (hi-lo+offset) ≤ ((hi-400)*fees k:ℕ)) :
    HoldsAt n := by
  apply holdsAt_of_terminal_mark_with_square_trim (trim:=400) lower order (by omega) (by decide) band
    (fun large => square_bound lower order upper large band) _ positive
  intro A side
  apply marked_readout_of_fee_total fees
    ((centered_bank_fee_total (by omega : 3200 ≤ hi-400) fees).trans (by exact_mod_cast budget))
    (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
  intro p prime rough last
  have bucket : p ∈ MarkBuckets.bucket 1600 (hi-400) := by
    rw [←physical_bucket]
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last,prime⟩,rough⟩
  obtain ⟨slot,offset,words,cycle,before,readable,physical,offer⟩ :=
    read A side (smallScore p) (score_members.mp bucket).2.1 ((BuchstabTwoCut.score_lt_edge prime).mpr last)
  exact quote_of_readable lower order upper prime rough last cycle before readable physical offer

#print axioms holdsAt_of_row

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows
