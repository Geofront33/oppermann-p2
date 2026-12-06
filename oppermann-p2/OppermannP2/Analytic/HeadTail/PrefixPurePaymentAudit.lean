import OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit

/-! The concrete pure marked budget in the normalization of the shifted
count. Only accepted box geometry and a transported bound per rectangle
are inputs. -/

namespace OppermannP2.PrefixPureRay
open Real Finset PrefixPurePrice PrefixCrossedConstantsAudit

noncomputable section

private theorem weighted_eta_cap {L : ℝ} (height : 1262 ≤ L) :
    0.74 * primeEta L ≤ 0.061 := by
  unfold primeEta
  have q : sqrt (1.02/(0.123*L)) ≤ 0.061/0.74 := by
    apply (sqrt_le_iff).2
    refine ⟨by norm_num, ?_⟩
    have den : (0.123:ℝ)*1262 ≤ 0.123*L := by linarith only [height]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1.02) (by norm_num) den).trans (by norm_num)
  linarith only [q]

/-- Entire-ray pure contribution, after paying the one shifted rank
comparison and the mark coefficient. -/
theorem pure_payment (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {h r V0 : ℝ} (height : 1821 ≤ h)
    (rad : 0.4851*(2:ℝ)^(h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.0875*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T,S k ≤ r/2 * primeEta (h*log 2) * (D r k+V h r k)) :
    (0.74*(1.02+0.32*log (1104*(h*log 2))))*(∑ k∈T,S k) ≤ 0.00124*(r*V0) := by
  let L := h*log 2
  let J := 1.02+0.32*log (1104*L)
  let w := 0.74*primeEta L
  have lp : 0<L := lt_of_lt_of_le (by norm_num) (height_log_window height).1
  have rp : 0<r := (show 0 < 0.4851*(2:ℝ)^(h/2) by positivity).trans_le rad
  have j0 : 0≤J := by
    have log0 : 0≤log (1104*L) := log_nonneg (by linarith only [(height_log_window height).1])
    dsimp [J]
    positivity
  have w0 : 0≤w := by dsimp [w,primeEta]; positivity
  have feeBound := fee_le height j0 (comparison_ray height) w0
    (weighted_eta_cap (height_log_window height).1)
  have bound := geometric_price_sum T height rad degree short marked
  have total := sum_le_sum box_price
  rw [←mul_sum] at total
  change (∑ k∈T,S k) ≤ r/2*primeEta L*(∑ k∈T,(D r k+V h r k)) at total
  calc
    _ ≤ (0.74*J) * (r/2 * primeEta L * (∑ k∈T,(D r k+V h r k))) :=
      mul_le_mul_of_nonneg_left total (by positivity)
    _ = (r/2*J*w) * (∑ k∈T,(D r k+V h r k)) := by dsimp only [w]; ring
    _ ≤ (r/2*J*w) * (2*((10.05*10.9/0.4851)*(h/1821)*(0.0875*h+1)*
        (2:ℝ)^(-(1/58:ℝ)*h)+1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h))) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (r/L)*fee h J w := by
      unfold fee
      change r/2*J*w*(2*_) = (r/L)*(L*J*w*_)
      field_simp [lp.ne']
    _ ≤ (r/L)*0.0056 := mul_le_mul_of_nonneg_left feeBound (by positivity)
    _ = 0.00124*(r*(0.56/(0.124*L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume rp.le) (by norm_num)

#print axioms pure_payment

end
end OppermannP2.PrefixPureRay
