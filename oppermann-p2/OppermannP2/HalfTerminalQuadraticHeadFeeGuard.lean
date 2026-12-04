import OppermannP2.HalfTerminalQuadraticHeadChordBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A uniform allowance absorbs a small change of local fees without repricing
the five checked head tapes or the two checked tail panels. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset Real LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Elementary (up)
open Joint.PrimeSegments (recorded)
open HalfJoint (localFee «width»)
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

abbrev feeGuard : ℕ := 667
abbrev debitGuard : ℕ := 160747

theorem uniform_fee_guard {Y logBound guard : ℕ} (within : Y ≤ 128*logBound) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(guard:ℝ)/p) ≤
      ((guard*(logBound+1):ℕ):ℝ) := by
  have edgeCap : edge Y ≤ ((2:ℕ)^logBound:ℕ) := by
    calc
      edge Y ≤ edge ((128*logBound:ℕ):ℝ) := by
        unfold edge
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast within
      _ = _ := by
        unfold edge
        rw [show ((128*logBound:ℕ):ℝ)/128=(logBound:ℝ) by push_cast; ring,Real.rpow_natCast]
        simp only [Nat.cast_pow,Nat.cast_ofNat]
  have ceilCap : ⌈edge Y⌉₊ ≤ (2:ℕ)^logBound := Nat.ceil_le.mpr edgeCap
  let primes := (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p)
  have included : primes ⊆ Icc 1 (2^logBound) := by
    intro p member
    obtain ⟨before,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp member).1
    exact mem_Icc.mpr ⟨prime.pos,before.le.trans ceilCap⟩
  have harmonic := harmonic_le_one_add_log (2^logBound)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_pow,Nat.cast_ofNat,log_pow] at harmonic
  have total : (∑ m∈Icc 1 ((2:ℕ)^logBound),(m:ℝ)⁻¹) ≤ (logBound:ℝ)+1 := by
    have logTwo : log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have ln := mul_le_mul_of_nonneg_left logTwo (show (0:ℝ)≤logBound by positivity)
    linarith only [harmonic,ln]
  calc
    _ = (guard:ℝ)*(∑ p∈primes,(p:ℝ)⁻¹) := by simp only [primes,mul_sum,div_eq_mul_inv]
    _ ≤ (guard:ℝ)*(∑ m∈Icc 1 ((2:ℕ)^logBound),(m:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg included (by intros; positivity)) (by positivity)
    _ ≤ (guard:ℝ)*((logBound:ℝ)+1) := mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by simp

private theorem guardedVolume {Y : ℕ} (within : Y ≤ 30696) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(feeGuard:ℝ)/p) ≤ debitGuard :=
  uniform_fee_guard (logBound:=240) (by omega)

/-- The existing integer budgets accept a uniform guard on all physical prices. -/
theorem holdsAt_of_guarded_chord_reads {n : ℕ} (band : InFiniteScore 29504 31168 n)
    (fees : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ p : ℕ, p.Prime → 5793 ≤ p → (p:ℝ)<edge (rowTrim i) →
        (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*rowHi i:ℕ) (rowTrim i)/(rowTrim i) ≤
          (combinedFees i (headQuotes i) (smallScore p)+feeGuard:ℕ)) : HoldsAt n := by
  refine holdsAt_of_row_debits (budget:=fun i=>fullBudget i+debitGuard) band ?_ ?_
  · intro i
    have margin := fullBudget_room i
    exact (show fullBudget i+debitGuard+squareCost i < fullBudget i+squareCost i+9335182 by
      unfold debitGuard; omega).trans_le margin
  · intro i rowValid A side
    have count := i.isLt
    have lower : 3200≤rowTrim i := by rw [rowTrim_eq]; omega
    have upper : rowTrim i≤30696 := by rw [rowTrim_eq]; omega
    let head := combinedFees i (headQuotes i)
    have baseBudget := (centeredMarkingWord_le_head_add_tail i (headQuotes i)).trans (headTailBudget i)
    have base : (∑ p ∈ (Nat.primesBelow ⌈edge (rowTrim i)⌉₊).filter (fun p=>5793≤p),
        (head (smallScore p):ℝ)/p) ≤ fullBudget i :=
      (centered_bank_fee_total lower head).trans (by exact_mod_cast baseBudget)
    have extra := guardedVolume upper
    have total : (∑ p ∈ (Nat.primesBelow ⌈edge (rowTrim i)⌉₊).filter (fun p=>5793≤p),
        ((head (smallScore p)+feeGuard:ℕ):ℝ)/p) ≤ ((fullBudget i+debitGuard:ℕ):ℝ) := by
      simp only [Nat.cast_add,add_div,sum_add_distrib]
      exact add_le_add base extra
    exact marked_readout_of_fee_total (n:=n) (A:=A) (J:=2*rowHi i) (Y:=rowTrim i) (Q:=Grid.Q)
      (cost:=fullBudget i+debitGuard) (fun k=>head k+feeGuard) total
      (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (fees i rowValid A side)

#print axioms holdsAt_of_guarded_chord_reads
#print axioms uniform_fee_guard

end OppermannP2.HalfTerminalQuadratic.CompressedTail
