import OppermannP2.HalfTerminalFiveConclusion
import OppermannP2.HalfTerminalQuadraticCenteredCost

/-! The marked debit for a five-column row using directed, verified prime masses. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.Cutpoints LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint (marked)
open SievePointwise (halfSupport)
open HalfGreaves (peakWeight)
open HalfJoint (localFee sum_localFee «width» grossWord)
open HalfTerminalQuadratic (lowWord middleWord centeredSuffix)
open private bucket_mem from LegendreP2.BuchstabTwoCutSums
open private fee_buckets score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private complete_low complete_middle split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees
open private edge_mono from OppermannP2.HalfTerminalQuadraticPrimeCost

set_option maxRecDepth 35000
set_option maxHeartbeats 1800000

def centeredDebitFrom (Z Y : ℕ) (f : ℕ → ℕ) : ℕ :=
  lowWord (fun k => if k<Z then 0 else f k) + middleWord f + centeredSuffix (Y-3200) f

def centeredDebit (Y : ℕ) (f : ℕ → ℕ) : ℕ := centeredDebitFrom 1664 Y f

private theorem cutoff_edge (bits : ℕ) : edge (128*bits:ℕ) = (2:ℝ)^bits := by
  have score : ((128*bits:ℕ):ℝ)/128=(bits:ℝ) := by push_cast; ring
  unfold edge
  rw [score,Real.rpow_natCast]

private theorem physical_bucket {bits Y : ℕ} :
    (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p => 2^bits≤p) = bucket (128*bits) Y := by
  ext p
  rw [mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,bucket_mem]
  rw [cutoff_edge]
  constructor
  · rintro ⟨⟨high,prime⟩,low⟩
    exact ⟨prime,by exact_mod_cast low,high⟩
  · rintro ⟨prime,low,high⟩
    exact ⟨⟨high,prime⟩,by exact_mod_cast low⟩

/-- The two finite reciprocal banks can be combined with any verified bound
on the tail starting at score 3200. -/
theorem feeMassFrom_le_of_tail {Z Y high : ℕ} (lo : 1600 ≤ Z) (bank : Z ≤ 2816)
    (live : 3200 ≤ Y) (f : ℕ → ℕ)
    (tail : (∑ p∈bucket 3200 Y,(f (smallScore p):ℝ)/p) ≤ high) :
    (∑ p∈bucket Z Y,(f (smallScore p):ℝ)/p) ≤
      ((lowWord (fun k => if k<Z then 0 else f k)+middleWord f+high : ℕ) : ℝ) := by
  let trim : ℕ → ℕ := fun k => if k<Z then 0 else f k
  have low := complete_low trim
  change (∑ p∈bucket 1600 2816,(trim (smallScore p):ℝ)/p) ≤ lowWord trim at low
  rw [split_bucket (a:=1600) (b:=Z) (c:=2816) lo bank,
    sum_union (disjoint_bucket 1600 Z 2816)] at low
  have zero : (∑ p∈bucket 1600 Z,(trim (smallScore p):ℝ)/p)=0 := by
    apply sum_eq_zero
    intro p hp
    simp [trim,(score_members.mp hp).2.2]
  rw [zero,zero_add] at low
  have untrim (p : ℕ) (hp : p∈bucket Z 2816) : trim (smallScore p)=f (smallScore p) := by
    simp [trim,not_lt_of_ge (score_members.mp hp).2.1]
  have pointwise : ∀ p∈bucket Z 2816, (trim (smallScore p):ℝ)/p=(f (smallScore p):ℝ)/p := by
    intro p hp
    rw [untrim p hp]
  rw [sum_congr rfl pointwise] at low
  have medium := complete_middle f
  change (∑ p∈bucket 2816 3200,(f (smallScore p):ℝ)/p) ≤ middleWord f at medium
  rw [split_bucket (a:=Z) (b:=3200) (c:=Y) (bank.trans (by decide)) live,
    sum_union (disjoint_bucket Z 3200 Y),
    split_bucket (a:=Z) (b:=2816) (c:=3200) bank (by decide),
    sum_union (disjoint_bucket Z 2816 3200)]
  simpa only [Nat.cast_add,trim] using add_le_add (add_le_add low medium) tail

theorem centeredDebitFrom_sound {Z Y : ℕ} (lo : 1600 ≤ Z) (bank : Z ≤ 2816)
    (live : 3200 ≤ Y) (f : ℕ → ℕ) :
    (∑ p∈bucket Z Y,(f (smallScore p):ℝ)/p) ≤ centeredDebitFrom Z Y f := by
  have high := HalfTerminalQuadratic.centeredSuffix_sound (Y-3200) f
  rw [←fee_buckets,show 3200+(Y-3200)=Y by omega] at high
  exact feeMassFrom_le_of_tail lo bank live f high

theorem centeredDebit_sound {Y : ℕ} (live : 3200 ≤ Y) (f : ℕ → ℕ) :
    (∑ p∈bucket 1664 Y,(f (smallScore p):ℝ)/p) ≤ centeredDebit Y f :=
  centeredDebitFrom_sound (by decide) (by decide) live f

theorem marked_readout_prime_sum_at_bits {bits n A J Y Q : ℕ} (f : ℕ → ℕ)
    (inside : ∀ m∈halfSupport n A ((2:ℝ)^bits), 0 < m)
    (quotes : ∀ p : ℕ, p.Prime → 2^bits ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Q:ℝ)/«width» n)*localFee n A p (2^bits:ℕ) J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/«width» n*(∑ m∈halfSupport n A ((2:ℝ)^bits),peakWeight n A m*marked J Y m)/Y ≤
      ∑ p ∈ bucket (128*bits) Y, (f (smallScore p):ℝ)/p := by
  let cut : ℕ := 2^bits
  have cutCast : (cut:ℝ)=(2:ℝ)^bits := by simp [cut]
  rw [←cutCast] at inside ⊢
  rw [sum_localFee n A cut J Y inside,mul_sum,sum_div]
  rw [←physical_bucket (bits:=bits)]
  apply sum_le_sum
  intro p hp
  obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have value := quotes p prime (mem_filter.mp hp).2 (Nat.lt_ceil.mp below)
  apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
  convert value using 1
  ring

theorem marked_readout_prime_sum {n A J Y Q : ℕ} (f : ℕ → ℕ)
    (inside : ∀ m∈halfSupport n A 8192, 0 < m)
    (quotes : ∀ p : ℕ, p.Prime → 8192 ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Q:ℝ)/«width» n)*localFee n A p 8192 J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/«width» n*(∑ m∈halfSupport n A 8192,peakWeight n A m*marked J Y m)/Y ≤
      ∑ p ∈ bucket 1664 Y, (f (smallScore p):ℝ)/p := by
  simpa only [show (2:ℝ)^13=8192 by norm_num] using marked_readout_prime_sum_at_bits (bits:=13)
    f (by rwa [show (2:ℝ)^13=8192 by norm_num]) quotes

theorem marked_readout_centered_at_bits {bits n A J Y Q : ℕ}
    (lo : 1600 ≤ 128*bits) (bank : 128*bits ≤ 2816) (live : 3200 ≤ Y) (f : ℕ → ℕ)
    (inside : ∀ m∈halfSupport n A ((2:ℝ)^bits), 0 < m)
    (quotes : ∀ p : ℕ, p.Prime → 2^bits ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Q:ℝ)/«width» n)*localFee n A p (2^bits:ℕ) J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/«width» n*(∑ m∈halfSupport n A ((2:ℝ)^bits),peakWeight n A m*marked J Y m)/Y ≤
      centeredDebitFrom (128*bits) Y f :=
  (marked_readout_prime_sum_at_bits f inside quotes).trans (centeredDebitFrom_sound lo bank live f)

theorem marked_readout_centered {n A J Y Q : ℕ} (live : 3200 ≤ Y) (f : ℕ → ℕ)
    (inside : ∀ m∈halfSupport n A 8192, 0 < m)
    (quotes : ∀ p : ℕ, p.Prime → 8192 ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Q:ℝ)/«width» n)*localFee n A p 8192 J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/«width» n*(∑ m∈halfSupport n A 8192,peakWeight n A m*marked J Y m)/Y ≤ centeredDebit Y f :=
  (marked_readout_prime_sum f inside quotes).trans (centeredDebit_sound live f)

/-- Neighboring rows can use a common price envelope. Extend the summation
range only after comparing the actual, nonnegative reciprocal-prime sums. -/
theorem marked_readout_of_envelope {n A J Y Q top : ℕ} (live : 3200 ≤ top) (room : Y ≤ top)
    (f envelope : ℕ → ℕ) (prices : ∀ k, 1664 ≤ k → k < Y → f k ≤ envelope k)
    (inside : ∀ m ∈ halfSupport n A 8192, 0 < m)
    (quotes : ∀ p : ℕ, p.Prime → 8192 ≤ p → (p:ℝ) < edge Y →
      (p:ℝ)*((Q:ℝ)/«width» n)*localFee n A p 8192 J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/«width» n*(∑ m ∈ halfSupport n A 8192,peakWeight n A m*marked J Y m)/Y ≤
      centeredDebit top envelope := by
  apply (marked_readout_prime_sum f inside quotes).trans
  apply le_trans _ (centeredDebit_sound live envelope)
  have contained : bucket 1664 Y ⊆ bucket 1664 top := by
    intro p hp
    rw [bucket_mem] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.trans_le (edge_mono (by exact_mod_cast room))⟩
  apply (sum_le_sum (g := fun p : ℕ => (envelope (smallScore p):ℝ)/p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => by positivity))
  intro p hp
  have inBand := (score_members.mp hp).2
  exact div_le_div_of_nonneg_right (by exact_mod_cast prices _ inBand.1 inBand.2) (Nat.cast_nonneg _)

theorem holdsAt_of_centered_quotes {n lo hi : ℕ}
    (lower : 25984 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 29504) (band : InFiniteScore lo hi n)
    (f : ℕ → ℕ)
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p : ℕ, p.Prime → 8192 ≤ p → (p:ℝ)<edge (hi-416:ℕ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤ f (smallScore p))
    (positive : centeredDebit (hi-416) f+squareWord (hi-416)<grossWord (baseWord lo) hi (hi-416)) :
    HoldsAt n := by
  apply holdsAt_of_marked_debit lower order upper band _ positive
  intro A side
  exact marked_readout_centered (by omega) f (fun m hm =>
    (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (quotes A side)

theorem holdsAt_of_centered_quotes_shifted {n lo hi bits : ℕ}
    (large : 511 ≤ n) (start : 1 ≤ lo) (live : 3616 ≤ hi) (fit : lo-1 ≤ 33536)
    (separation : HalfGreaves.cubeExponent hi+bits ≤ (lo-1)/128) (band : InFiniteScore lo hi n)
    (f : ℕ → ℕ)
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p : ℕ, p.Prime → 8192 ≤ p → (p:ℝ)<edge (hi-416:ℕ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤ f (smallScore p))
    (positive : centeredDebit (hi-416) f+squareWordAt bits (hi-416) <
      grossWord (baseWord (lo-1)) hi (hi-416)) :
    HoldsAt n := by
  refine holdsAt_of_marked_debit_at_anchor large start (by omega) separation band ?_ ?_ positive
  · intro _ _
    exact half_window_hard_of_width_score fit
      (by simpa only [halfRadius] using half_length_score large start band.1)
  · intro A side
    exact marked_readout_centered (by omega) f (fun m hm =>
      (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (quotes A side)

#print axioms centeredDebitFrom_sound
#print axioms centeredDebit_sound
#print axioms marked_readout_centered
#print axioms marked_readout_of_envelope
#print axioms holdsAt_of_centered_quotes
#print axioms holdsAt_of_centered_quotes_shifted

end OppermannP2.HalfTerminalFive
