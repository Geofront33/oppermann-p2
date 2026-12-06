import OppermannP2.HalfTerminalQuadraticCenteredCost

/-! A directed endpoint comparison improves the centered reciprocal error. -/

namespace OppermannP2.HalfTerminalQuadratic

open Real Finset Chebyshev MeasureTheory LegendreP2 LegendreP2.Cutpoints LegendreP2.FiniteSieve
open LegendreP2.DusartReduction (D g E kernel difference)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2.MarkBuckets (bucket bucket_eq)
open LegendreP2.PrimeMass (bin_eq)
open SchoenfeldUpstream
open ButheTransfer.ReciprocalBins
open ExplicitChebyshevButhe (logDen)
open HalfJoint (localFee «width»)
open private logC sqrtC kernel_le from OppermannP2.Analytic.SchoenfeldBJSTail
open private endpoint endpoint_upper from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private splice_eq endpoint_ticks from OppermannP2.HalfTerminalQuadraticCenteredCost
open private edge_mono from OppermannP2.HalfTerminalQuadraticPrimeCost

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

private abbrev A : ℝ := (2:ℝ)^25
private abbrev C : ℝ := (2:ℝ)^28

theorem centered_anchor_drop : D C - D A ≤ -0.000009 := by
  let x := jointBase25
  let y := reciprocal0233_9
  have firstNat : x.point=2^25 := jointBase25_point
  have lastNat : y.point=2^28 := by decide +kernel
  have first : (x.point:ℝ)=A := by rw [firstNat]; norm_num
  have last : (y.point:ℝ)=C := by rw [lastNat]; norm_num
  have ⟨xl,_⟩ := Carry.fixedEndpointWords jointBase25_valid (by decide +kernel)
  have ⟨_,yu⟩ := Carry.fixedEndpointWords reciprocal0233_9_valid (by decide +kernel)
  have accepted : y.hi-(logLogWords y.point).1-(x.lo-(logLogWords x.point).2) ≤
      -(368640000:ℤ) := by decide +kernel
  have xOne : 1 < (x.point:ℝ) := by rw [first]; norm_num
  have yOne : 1 < (y.point:ℝ) := by rw [last]; norm_num
  have relation := sub_le_sub yu xl
  have scaled : (logDen:ℝ)*(D C-D A) ≤ -(368640000:ℝ) := by
    rw [←first,←last,←shifted_difference 3268999 xOne yOne,mul_sub]
    exact relation.trans (by exact_mod_cast accepted)
  norm_num [logDen] at scaled
  linarith only [scaled]

private theorem theta_anchor_lower : (268396820:ℝ) ≤ theta C := by
  let n : ℕ := 268435456
  let m : ℕ := 268437139
  have endpointValue : (268413660:ℝ) ≤ theta (m:ℝ) := by
    apply le_trans ?_ (show _ ≤ theta (m:ℝ) from CompactThetaCount.compact0141_3_valid.1.1)
    norm_num [CompactThetaCount.compact0141_3,ExplicitChebyshevButhe.logDen]
  have logm : log (m:ℝ) ≤ 20 := by
    apply (log_le_log (by norm_num [m] : (0:ℝ) < m)
      (by norm_num [m] : (m:ℝ) ≤ (2:ℝ)^28*(257/256))).trans
    rw [log_mul (by positivity) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<257/256)]
  have compared : CompactThetaCount.blockPrimes n m ⊆ (Ioc n m).filter Odd := by
    intro p hp
    obtain ⟨interval,prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨interval,prime.odd_of_ne_two (by
      have lo := (mem_Ioc.mp interval).1
      unfold n at lo
      omega)⟩
  have maxCount : ((Ioc n m).filter Odd).card ≤ 842 := by decide +kernel
  have count := (card_le_card compared).trans maxCount
  have diff : theta (m:ℝ)-theta (n:ℝ) ≤ 16840 := calc
    _ = _ := CompactThetaCount.theta_increase (by decide : n ≤ m)
    _ ≤ ∑ p ∈ CompactThetaCount.blockPrimes n m,(20:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨interval,prime⟩ := mem_filter.mp hp
      exact (log_le_log (Nat.cast_pos.mpr prime.pos)
        (Nat.cast_le.mpr (mem_Ioc.mp interval).2)).trans logm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have cardBound : ((CompactThetaCount.blockPrimes n m).card:ℝ) ≤ 842 := by exact_mod_cast count
      linarith only [cardBound]
  rw [show C=(n:ℝ) by norm_num [C,n]]
  linarith only [diff,endpointValue]

private theorem centered_after_anchor_with_slack {b : ℝ} (high : C ≤ b) :
    D b-D A ≤ endpoint b-0.0000011 := by
  have cp : 1 < C := by norm_num
  have divisor : 0 < C*log C := by have := log_pos cp; positivity
  have left : -(g C*E C) ≤ 0.0000075 := by
    unfold g E
    rw [show -((C*log C)⁻¹*(theta C-C)) = (C-theta C)/(C*log C) by rw [div_eq_mul_inv]; ring]
    apply (div_le_iff₀ divisor).mpr
    have th := theta_anchor_lower
    have ll := logC.1
    norm_num [C] at th ll ⊢
    linarith only [th,ll]
  have upper := endpoint_upper TailPrimeInputsRH.rh ((by norm_num : (33554432:ℝ) ≤ C).trans high)
  have integral : (∫ t in C..b,kernel t*E t) ≤ 0.0000004 := by
    apply (kernel_le TailPrimeInputsRH.rh (a:=C) le_rfl high).trans
    rw [sqrtC]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19.407) logC.1 2
    apply (div_le_iff₀ (by positivity : 0 < (16384:ℝ)*(log C)^2)).mpr
    linarith only [pow,logC.2]
  have fromAnchor : D b-D C ≤ 0.0000079+endpoint b := by
    rw [difference cp high]
    linarith only [left,upper,integral]
  calc
    D b-D A = (D b-D C)+(D C-D A) := by ring
    _ ≤ 0.0000079+endpoint b+(-0.000009) := add_le_add fromAnchor centered_anchor_drop
    _ ≤ endpoint b-0.0000011 := by linarith

private theorem centered_after_anchor {b : ℝ} (high : C ≤ b) : D b-D A ≤ endpoint b :=
  (centered_after_anchor_with_slack high).trans (by linarith)

def sharperUpperTicks (k : ℕ) : ℕ :=
  if k < 3584 then centeredUpperTicks k else
    min (centeredUpperTicks k)
      (up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)))

theorem centered_error_sharper_upper {k : ℕ} (early : 3200 ≤ k) :
    centeredError k ≤ (sharperUpperTicks k:ℝ)/centeredPrecision := by
  by_cases compact : k < 3584
  · simpa only [sharperUpperTicks,ite_eq_left compact] using centered_error_upper early
  have high : C ≤ edge (k:ℕ) := by
    have location : edge (3584:ℕ)=C := splice_eq
    rw [←location]
    exact edge_mono (by exact_mod_cast Nat.le_of_not_gt compact)
  rw [sharperUpperTicks,ite_eq_right compact,Nat.cast_min,
    ←min_div_div_right (by norm_num [centeredPrecision])]
  exact le_min (centered_error_upper early) ((centered_after_anchor high).trans (endpoint_ticks early))

#print axioms centered_anchor_drop
#print axioms centered_error_sharper_upper

end OppermannP2.HalfTerminalQuadratic
