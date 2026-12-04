import OppermannP2.Analytic.ReciprocalCertificate.T131072G4.Stage0059

/-! Reuse the checked reciprocal prefix, stopping at the implicit sieve's exact anchor. -/

namespace OppermannP2.ButheTransfer.ReciprocalBins

open Real LegendreP2.DusartReduction LegendreP2.Cutpoints
open OppermannP2.ExplicitChebyshevButhe (logDen)
open private scaled_log_words from OppermannP2.Analytic.ButheReciprocalLedger

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

checkedReciprocalTile jointBase25 after reciprocal0059_0 from reciprocal0059_0_valid at 33546141 width 8292,
  3268999, 2048000000 using [(4094,9), (4095,9), (103,4)]

theorem jointBase25_point : jointBase25.point=2^25 := by decide +kernel

theorem Carry.fixedEndpointWords {base : ℕ} {budget : ℤ} {s : Carry}
    (valid : s.Correct base budget) (fits : LogAdmissible s.point) :
    (((s.lo-(logLogWords s.point).2:ℤ):ℝ) ≤ (logDen:ℝ)*shifted base s.point) ∧
    ((logDen:ℝ)*shifted base s.point ≤ ((s.hi-(logLogWords s.point).1:ℤ):ℝ)) := by
  rw [shifted,Nat.floor_natCast,mul_sub]
  constructor
  · rw [Int.cast_sub]
    exact sub_le_sub valid.massWords.1 (scaled_log_words fits).2
  · rw [Int.cast_sub]
    exact sub_le_sub valid.massWords.2 (scaled_log_words fits).1

/-- Compare the absolute discrepancy of two checked carries using their
directed endpoint words. -/
theorem Carry.absolute_of_endpoint_words {base : ℕ} {budget amount : ℤ} {x y : Carry}
    (cx : x.Correct base budget) (cy : y.Correct base budget)
    (fx : LogAdmissible x.point) (fy : LogAdmissible y.point)
    (hx : 1 < (x.point:ℝ)) (hy : 1 < (y.point:ℝ))
    (lo : -amount ≤ y.lo-(logLogWords y.point).2-(x.hi-(logLogWords x.point).1))
    (hi : y.hi-(logLogWords y.point).1-(x.lo-(logLogWords x.point).2) ≤ amount) :
    |D (y.point:ℝ)-D (x.point:ℝ)| ≤ (amount:ℝ)/(logDen:ℝ) := by
  obtain ⟨xl,xu⟩ := fixedEndpointWords cx fx
  obtain ⟨yl,yu⟩ := fixedEndpointWords cy fy
  have denPos : (0:ℝ)<(logDen:ℝ) := by norm_num [logDen]
  rw [←shifted_difference base hx hy,abs_le]
  constructor
  · rw [←neg_div]
    apply (div_le_iff₀ denPos).2
    rw [mul_comm,mul_sub]
    have signed := sub_le_sub yl xu
    apply le_trans ?_ signed
    exact_mod_cast lo
  · apply (le_div_iff₀ denPos).2
    rw [mul_comm,mul_sub]
    have signed := sub_le_sub yu xl
    apply signed.trans
    exact_mod_cast hi

#print axioms jointBase25_valid
#print axioms Carry.fixedEndpointWords
#print axioms Carry.absolute_of_endpoint_words

end OppermannP2.ButheTransfer.ReciprocalBins
