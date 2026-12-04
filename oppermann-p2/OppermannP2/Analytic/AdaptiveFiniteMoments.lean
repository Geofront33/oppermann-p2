import OppermannP2.Analytic.AdaptiveSmallMoments
import LegendreP2.CompletePrimes

/-! Exact finite moments from the previously certified prime bitmap. A
balanced traversal replaces enumeration via Nat.Prime in the kernel. -/

namespace OppermannP2.AdaptiveFiniteMoments

open Finset AdaptiveSmallMoments AdaptiveMoments
open LegendreP2.CompletePrimes
open private fourthFloor le_fourthFloor from OppermannP2.Analytic.AdaptiveSmallMoments

/-- Sum the requested power over the set bits in a dyadic slice. -/
def bitmapMoment (strong : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, start, mask => if mask.testBit 0 then start^(degree strong-1) else 0
  | depth+1, start, mask =>
      if mask = 0 then 0 else
        bitmapMoment strong depth start (mask % 2^(2^depth)) +
          bitmapMoment strong depth (start+2^depth) (mask >>> 2^depth)

theorem bitmapMoment_spec (strong : Bool) (depth start mask : ℕ) :
    bitmapMoment strong depth start mask =
      ∑ i ∈ range (2^depth), if mask.testBit i then (start+i)^(degree strong-1) else 0 := by
  induction depth generalizing start mask with
  | zero => simp [bitmapMoment]
  | succ depth ih =>
    rw [bitmapMoment]
    split_ifs with empty
    · simp [empty]
    · rw [ih, ih, pow_succ, Nat.mul_two, sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp only [Nat.testBit_mod_two_pow, mem_range.mp hi, decide_true, Bool.true_and]
      · apply sum_congr rfl
        intro i _
        simp only [Nat.testBit_shiftRight, Nat.add_assoc]

/-- Combine two already certified integer moments without recomputing their subtrees. -/
theorem bitmapMoment_join {strong : Bool} {depth start mask left right : ℕ}
    (nonzero : mask ≠ 0)
    (lo : bitmapMoment strong depth start (mask % 2^(2^depth)) = left)
    (hi : bitmapMoment strong depth (start+2^depth) (mask >>> 2^depth) = right) :
    bitmapMoment strong (depth+1) start mask = left+right := by
  rw [bitmapMoment, ite_eq_right nonzero, lo, hi]

def primeBitmap (start stop : ℕ) : ℕ := (bits >>> start) % 2^(stop-start)

def sliceMoment (start stop : ℕ) (strong : Bool) : ℕ :=
  bitmapMoment strong ((stop-start).log2+1) start (primeBitmap start stop)

/-- The sliced sum is exactly the prime moment on the indicated integer interval. -/
theorem sliceMoment_eq {start stop : ℕ} (cap : stop ≤ limit) (strong : Bool) :
    sliceMoment start stop strong =
      ∑ p ∈ (Ico start stop).filter Nat.Prime, p^(degree strong-1) := by
  rw [sliceMoment, bitmapMoment_spec, sum_filter, sum_Ico_eq_sum_range]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (Nat.lt_log2_self (n := stop-start)).le)
  · intro i hi
    have outside := (mem_sdiff.mp hi).2
    have miss : ¬ i < stop-start := by simpa only [mem_range] using outside
    simp only [primeBitmap, Nat.testBit_mod_two_pow, miss, decide_false, Bool.false_and,
      Bool.false_eq_true, ite_false]
  · intro i hi
    have inside := mem_range.mp hi
    have bound : start+i < limit := (show start+i < stop by omega).trans_le cap
    simp only [primeBitmap, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, inside, decide_true,
      Bool.true_and, bits_spec bound]

def first (v : ℕ) : ℕ := fourthFloor (2^(v-1)-1)+1
def stop (v : ℕ) : ℕ := fourthFloor (2^v-1)+1

def bitmapFiniteMoment (v : ℕ) (strong : Bool) : ℕ := sliceMoment (first v) (stop v) strong

private theorem stop_le_limit {v : ℕ} (hv : v ≤ 88) : stop v ≤ limit := by
  unfold stop
  apply Nat.succ_le_of_lt
  by_contra! tall
  have raised := le_fourthFloor.mp tall
  have power : (2:ℕ)^v ≤ (2:ℕ)^88 := Nat.pow_le_pow_right (by decide) hv
  have strict : (2:ℕ)^v-1 < (2:ℕ)^v := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  exact (not_lt_of_ge raised) (strict.trans_le (power.trans (by decide : (2:ℕ)^88 ≤ limit^4)))

/-- Replace the finite prime-filtered enumeration by the certified bitmap. -/
theorem finiteMoment_eq_bitmap {v : ℕ} (hv : v ≤ 88) (strong : Bool) :
    finiteMoment v strong = bitmapFiniteMoment v strong := by
  rw [bitmapFiniteMoment, sliceMoment_eq (stop_le_limit hv), finiteMoment, finitePrimes]
  have interval :
      Ioc (fourthFloor (2^(v-1)-1)) (fourthFloor (2^v-1)) = Ico (first v) (stop v) := by
    ext p
    simp only [first, stop, mem_Ioc, mem_Ico]
    omega
  rw [interval]

/-- A checked bitmap moment can be used directly in a coefficient checkpoint. -/
theorem archiveMass_eq_of_bitmap {v word : ℕ} (lo : 40 < v) (hi : v ≤ 88) (strong : Bool)
    (checked : bitmapFiniteMoment v strong = word) :
    archiveMass v strong = finiteWord v strong word := by
  rw [archiveMass, ite_eq_right (not_le_of_gt lo), ite_eq_left hi, finiteMoment_eq_bitmap hi, checked]

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- A kernel regression for the first two finite score slices and both powers. -/
theorem first_two_slices :
    bitmapFiniteMoment 41 false = 30175 ∧ bitmapFiniteMoment 41 true = 37989539911 ∧
    bitmapFiniteMoment 42 false = 39910 ∧ bitmapFiniteMoment 42 true = 71223931222 := by
  decide +kernel

theorem score42_mass_words :
    archiveMass 42 false = 5356629524480 ∧ archiveMass 42 true = 4558331598208 := by
  constructor
  · exact (archiveMass_eq_of_bitmap (by decide) (by decide) false first_two_slices.2.2.1).trans
      (by decide +kernel)
  · exact (archiveMass_eq_of_bitmap (by decide) (by decide) true first_two_slices.2.2.2).trans
      (by decide +kernel)

#print axioms finiteMoment_eq_bitmap
#print axioms score42_mass_words

end OppermannP2.AdaptiveFiniteMoments
