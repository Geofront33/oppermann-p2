import OppermannP2.Analytic.TailA8RepricedSound
import OppermannP2.Analytic.TailA8NoPsiNumbers
import OppermannP2.Analytic.SchoenfeldShortIntegrated

/-! Exact rounded errors for an A8 repricing without the finite ψ band. -/

namespace OppermannP2.TailA8Repriced

open Real LegendreP2 DusartReduction DyadicPrimeMass DyadicRosserSchedule
open private ButheTransfer.le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer

open NoFinitePsi (fractionalSqrt)

private theorem fractionalSqrt_checked : ∀ r : Fin 8,
    0 < fractionalSqrt r ∧ (fractionalSqrt r)^8 ≤ 1000^8*2^(r : ℕ) := by decide +kernel

private theorem sqrt_price {k : ℕ} :
    (fractionalSqrt (k%8):ℝ)/1000 * (2:ℝ)^(k/8:ℕ) ≤ sqrt (boundary k) := by
  let r := k % 8
  have rt : r < 8 := Nat.mod_lt _ (by decide)
  have check := (fractionalSqrt_checked ⟨r,rt⟩).2
  have eighth : (((fractionalSqrt r:ℝ)/1000)^8) ≤ (2:ℝ)^r := by
    have h : ((fractionalSqrt r:ℝ)^8) ≤ (1000:ℝ)^8*(2:ℝ)^r := by exact_mod_cast check
    rw [div_pow,div_le_iff₀ (by positivity : 0 < (1000:ℝ)^8)]
    simpa only [mul_comm] using h
  have bound := ButheTransfer.le_root_of_pow_le (d:=8)
    (show 0 ≤ (fractionalSqrt r:ℝ)/1000 by positivity) (by decide) eighth
  have e : ((2:ℝ)^r)^((8:ℝ)⁻¹) = (2:ℝ)^((r:ℝ)/8) := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
  change (fractionalSqrt r:ℝ)/1000 ≤ ((2:ℝ)^r)^((8:ℝ)⁻¹) at bound
  rw [e] at bound
  have split : (k:ℝ)/4*(1/2) = (k/8:ℕ)+ (r:ℝ)/8 := by
    have h : 8*(k/8)+r=k := Nat.div_add_mod k 8
    have cast : 8*((k/8:ℕ):ℝ)+(r:ℝ)=k := by exact_mod_cast h
    linarith only [cast]
  unfold boundary
  rw [sqrt_eq_rpow, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2), split,
    rpow_add (by norm_num : (0:ℝ)<2), rpow_natCast]
  have two : (0:ℝ) ≤ (2:ℝ)^(k/8:ℕ) := by positivity
  exact (mul_le_mul_of_nonneg_right bound two).trans_eq (mul_comm _ _)

noncomputable section

theorem error_without_finite_psi (rh : RiemannHypothesis) {k : ℕ} (lo : 100 ≤ k) :
    |D (boundary (k+1))-D (boundary k)| ≤
      (63*(k:ℝ)*1000)/(4000*(fractionalSqrt (k%8):ℝ)*(2:ℝ)^(k/8:ℕ)) := by
  let a := boundary k
  let b := boundary (k+1)
  have ha : (2:ℝ)^25 ≤ a := by
    unfold a boundary
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have hk : (100:ℝ) ≤ k := by exact_mod_cast lo
    linarith only [hk]
  have hab : a ≤ b := by
    unfold a b boundary
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by norm_num)
  have hshort : log b-log a ≤ 1/2 := by
    dsimp only [a,b]
    rw [boundary_log,boundary_log]
    push_cast
    have e : ((k:ℝ)+1)/4*log 2-(k:ℝ)/4*log 2 = log 2/4 := by ring
    rw [e]
    linarith only [log_two_lt_d9]
  have l : log a ≤ 0.7*k/4 := by
    rw [show log a = (k:ℝ)/4*log 2 from boundary_log _]
    have h : log (2:ℝ) ≤ 0.7 := by linarith only [log_two_lt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]
  have low := sqrt_price (k:=k)
  have p : (0:ℝ) < fractionalSqrt (k%8) :=
    Nat.cast_pos.mpr (fractionalSqrt_checked ⟨_,Nat.mod_lt _ (by decide)⟩).1
  have w : (0:ℝ) < (fractionalSqrt (k%8):ℝ)/1000*(2:ℝ)^(k/8:ℕ) := by positivity
  calc
    _ ≤ 0.09*(log a/sqrt a) := SchoenfeldUpstream.short_reciprocal_integrated rh ha hab hshort
    _ ≤ 0.09*((0.7*k/4)/((fractionalSqrt (k%8):ℝ)/1000*(2:ℝ)^(k/8:ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_right l (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) w low)
    _ = _ := by field_simp; ring

#print axioms error_without_finite_psi

end

end OppermannP2.TailA8Repriced
