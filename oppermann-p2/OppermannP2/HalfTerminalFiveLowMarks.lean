import OppermannP2.HalfTerminalFiveLowReadout
import OppermannP2.HalfTerminalBankReplay

/-! The lower hard cutoff uses the same certified reciprocal-prime bank.
The full range of its early rows is inside the two finite bank portions. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.Cutpoints LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint (marked)
open SievePointwise (halfSupport)
open HalfGreaves (peakWeight)
open HalfJoint (localFee sum_localFee «width»)
open HalfTerminalQuadratic (middleWord)
open Greaves.Bank (span)
open Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open private bucket_mem from LegendreP2.BuchstabTwoCutSums
open private fee_buckets from OppermannP2.HalfTerminalQuadraticRowCost
open private complete_middle split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees
open private bankFee sum_bank reciprocal_scores_unique from OppermannP2.HalfTerminalBankReplay

def lowBankWord (fee : ℕ → ℕ) : ℕ :=
  (SimdReciprocal.allBins.map (bankFee 896 2816 fun k mass => up (fee k*mass) (2^70))).sum

private theorem low_bank_word_sound (f : ℕ → ℕ) :
    (∑ p∈bucket 896 2816,(f (smallScore p):ℝ)/p) ≤ lowBankWord f := by
  let word := fun k : ℕ => up (f k*(span k (k+1) SimdReciprocal.allBins).2) (2^70)
  have fast : lowBankWord f = ∑ k ∈ Ico 896 2816, word k := by
    symm
    exact sum_bank 896 2816 (fun k mass => up (f k*mass) (2^70))
      (fun _ => by rw [Nat.mul_zero]; rfl) _ reciprocal_scores_unique
  rw [fast,Finset.sum_Ico_eq_sum_range,show (2816:ℕ)=896+(2816-896) by decide,fee_buckets]
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  have live : 896+i < 2816 := by have := mem_range.mp hi; omega
  have bound := HalfTerminalQuadratic.bank_mass_sound live
  have rounded := up_real (f (896+i)*(span (896+i) (896+i+1) SimdReciprocal.allBins).2)
    (2^70) (by positivity)
  have mass :
      (∑ p ∈ bucket (896+i) (896+i+1),(1:ℝ)/p) ≤
        ((span (896+i) (896+i+1) SimdReciprocal.allBins).2:ℝ)/(2:ℝ)^70 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    simpa only [Greaves.Bank.numbers] using bound
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc] at rounded
  exact (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)).trans rounded

def lowMarksWord (f : ℕ → ℕ) : ℕ := lowBankWord f + middleWord f

theorem low_marks_word_sound {Y : ℕ} (room : Y ≤ 3200) (f : ℕ → ℕ) :
    (∑ p∈bucket 896 Y,(f (smallScore p):ℝ)/p) ≤ lowMarksWord f := by
  have contained : bucket 896 Y ⊆ bucket 896 3200 := by
    intro p hp
    rw [bucket_mem] at hp ⊢
    have top : edge (Y:ℕ) ≤ edge (3200:ℕ) := by
      unfold edge
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast room) (by norm_num))
    exact ⟨hp.1,hp.2.1,hp.2.2.trans_le top⟩
  refine (sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => by positivity)).trans ?_
  rw [split_bucket (a:=896) (b:=2816) (c:=3200) (by decide) (by decide),
    sum_union (disjoint_bucket 896 2816 3200),lowMarksWord,Nat.cast_add]
  exact add_le_add (low_bank_word_sound f) (complete_middle f)

theorem low_mark_readout {n A J Y : ℕ} (room : Y ≤ 3200) (f : ℕ → ℕ)
    (inside : ∀ m∈halfSupport n A 128, 0 < m)
    (quotes : ∀ p : ℕ, p.Prime → 128 ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 128 J Y/Y ≤ f (smallScore p)) :
    (Grid.Q:ℝ)/«width» n*(∑ m∈halfSupport n A 128,peakWeight n A m*marked J Y m)/Y ≤ lowMarksWord f := by
  have first : edge (896:ℕ) = 128 := by
    norm_num [edge,show (896:ℝ)/128=(7:ℕ) by norm_num,Real.rpow_natCast]
  have physical : (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p => 128≤p) = bucket 896 Y := by
    ext p
    rw [mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,bucket_mem,first]
    constructor
    · rintro ⟨⟨high,prime⟩,low⟩
      exact ⟨prime,by exact_mod_cast low,high⟩
    · rintro ⟨prime,low,high⟩
      exact ⟨⟨high,prime⟩,by exact_mod_cast low⟩
  rw [show (128:ℝ)=((128:ℕ):ℝ) by norm_num] at inside ⊢
  rw [sum_localFee n A 128 J Y inside,mul_sum,sum_div]
  apply le_trans _ (low_marks_word_sound room f)
  rw [←physical]
  apply sum_le_sum
  intro p hp
  obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have value := quotes p prime (mem_filter.mp hp).2 (Nat.lt_ceil.mp below)
  apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
  convert value using 1
  ring

#print axioms low_marks_word_sound
#print axioms low_mark_readout

end OppermannP2.HalfTerminalFive
