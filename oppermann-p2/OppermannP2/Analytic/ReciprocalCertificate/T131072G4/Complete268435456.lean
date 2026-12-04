import OppermannP2.Analytic.ReciprocalCertificate.T131072G4.Tail12Stage0233

namespace OppermannP2.ButheTransfer.ReciprocalBins

theorem reciprocalThrough268435456 {x y : ℝ}
    (lo : (3268999:ℝ) ≤ x) (ordered : x ≤ y) (hi : y ≤ 268435456) :
    LegendreP2.DusartReduction.D y-LegendreP2.DusartReduction.D x ≤ 0.00005 := by
  have last : reciprocal0233_9.point = 268435456 := by decide +kernel
  have lastReal : (reciprocal0233_9.point:ℝ) = (268435456:ℝ) := by exact_mod_cast last
  have b := reciprocal0233_9_valid.differences x y lo ordered (lastReal ▸ hi)
  change (40960000000000:ℝ)*_ ≤ (2048000000:ℝ) at b
  linarith only [b]

#print axioms reciprocalThrough268435456

theorem reciprocalExit{x : ℝ} (lo : (3268999:ℝ) ≤ x) (hi : x ≤ 268435456) :
    LegendreP2.DusartReduction.D (268435456:ℝ)-LegendreP2.DusartReduction.D x ≤ 0.00001 := by
  have last : reciprocal0233_9.point = 268435456 := by decide +kernel
  have lastReal : (reciprocal0233_9.point:ℝ) = (268435456:ℝ) := by exact_mod_cast last
  have bound := Carry.endpoint_difference (exit:=409600000) (by decide) reciprocal0233_9_valid
    (by decide +kernel) (by decide +kernel) lo (lastReal ▸ hi)
  rw [lastReal] at bound
  change (40960000000000:ℝ)*_ ≤ (409600000:ℝ) at bound
  linarith only [bound]

#print axioms reciprocalExit

theorem reciprocalAbsoluteLate{x y : ℝ} (lo_x : (2:ℝ)^25 ≤ x) (hi_x : x ≤ 268435456)
    (lo_y : (2:ℝ)^25 ≤ y) (hi_y : y ≤ 268435456) :
    |LegendreP2.DusartReduction.D y-LegendreP2.DusartReduction.D x| ≤ 0.00005 := by
  have last : reciprocal0233_9.point = 268435456 := by decide +kernel
  have lastReal : (reciprocal0233_9.point:ℝ) = (268435456:ℝ) := by exact_mod_cast last
  have cap (t : ℝ) (h : (2:ℝ)^25 ≤ t) : (3268999:ℝ) ≤ t := (by norm_num : (3268999:ℝ) ≤ 2^25).trans h
  have bound := Carry.absolute_late (rangeWord:=2048000000) (by decide) reciprocal0233_9_valid (by decide +kernel)
    (cap _ lo_x) (cap _ lo_y) (by norm_num [lateCut] at lo_x ⊢; exact lo_x)
    (by norm_num [lateCut] at lo_y ⊢; exact lo_y)
    (lastReal ▸ hi_x) (lastReal ▸ hi_y)
  exact bound.trans (by norm_num [OppermannP2.ExplicitChebyshevButhe.logDen])

#print axioms reciprocalAbsoluteLate

end OppermannP2.ButheTransfer.ReciprocalBins
