import OppermannP2.Analytic.JointDusartNear

/-! A reciprocal-prime bound at the cutoff used to locate the joint sieve's
implicit blocks. The common constant is the Meissel–Mertens constant. -/

namespace OppermannP2.JointDusart

open Real Filter Topology
open LegendreP2.DusartReduction
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable section

private theorem log_pow_div_sqrt {k : ℕ} (hk : 0 < k) {a b : ℝ} (ap : 0 < a)
    (ha : 2*(k:ℝ) ≤ log a) (hab : a ≤ b) :
    (log b)^k/sqrt b ≤ (log a)^k/sqrt a := by
  let alpha : ℝ := (2*(k:ℝ))⁻¹
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have alphaPos : 0 < alpha := by dsimp [alpha]; positivity
  have beginRange : exp alpha⁻¹ ≤ a := by
    apply (le_log_iff_exp_le ap).mp
    simpa only [alpha, inv_inv] using ha
  have order := log_div_self_rpow_antitoneOn alphaPos
    (show a ∈ Set.Ici (exp alpha⁻¹) from beginRange)
    (show b ∈ Set.Ici (exp alpha⁻¹) from beginRange.trans hab) hab
  have bp := ap.trans_le hab
  have lg : 0 ≤ log b := (by positivity : 0 ≤ 2*(k:ℝ)).trans (ha.trans (log_le_log ap hab))
  have exponent : alpha*(k:ℝ) = 1/2 := by
    dsimp [alpha]
    field_simp [kp.ne']
  have form (x : ℝ) (xp : 0 ≤ x) : (log x/x^alpha)^k = (log x)^k/sqrt x := by
    rw [div_pow, show (x^alpha)^k = sqrt x by
      rw [← Real.rpow_natCast, ← Real.rpow_mul xp, exponent, sqrt_eq_rpow]]
  have powered := pow_le_pow_left₀ (div_nonneg lg (rpow_nonneg bp.le alpha)) order k
  rwa [form b bp.le, form a ap.le] at powered

private theorem tailRadius_nonneg {x : ℝ} (hx : tailHeight ≤ x) : 0 ≤ tailRadius x := by
  have lg := tailHeight_log_lower.trans (log_le_log (by positivity : (0:ℝ) < tailHeight) hx)
  unfold tailRadius
  positivity

private theorem anchor_sqrt : (3000000000:ℝ) ≤ sqrt tailHeight :=
  le_sqrt_of_sq_le (by norm_num [tailHeight])

private theorem anchor_radius : tailRadius tailHeight ≤ 0.0000000016 := by
  have den : (0:ℝ) < 10*sqrt tailHeight := by positivity
  have rootBound : (10:ℝ)*3000000000 ≤ 10*sqrt tailHeight :=
    mul_le_mul_of_nonneg_left anchor_sqrt (by norm_num)
  unfold tailRadius
  apply (div_le_iff₀ den).mpr
  calc
    _ ≤ (45:ℝ)+3 := add_le_add tailHeight_log_upper le_rfl
    _ = (0.0000000016:ℝ)*(10*3000000000) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left rootBound (by norm_num)

private theorem log_near_lower {x : ℝ} (hx : lowerHeight ≤ x) : 17 ≤ log x :=
  lowerHeight_log.trans (log_le_log (by positivity : 0 < lowerHeight) hx)

private theorem ratio_at_25 : (log lowerHeight)^2/sqrt lowerHeight ≤ 0.052 := by
  have low : 0 ≤ log lowerHeight := by linarith only [lowerHeight_log]
  have up : log lowerHeight ≤ 17.33 := by
    rw [show lowerHeight = (2:ℝ)^25 from rfl, log_pow]
    linarith only [log_two_lt_d9]
  have sq := pow_le_pow_left₀ low up 2
  have rt : (5792:ℝ) ≤ sqrt lowerHeight := le_sqrt_of_sq_le (by norm_num [lowerHeight])
  apply (div_le_iff₀ (by positivity : 0 < sqrt lowerHeight)).mpr
  calc
    _ ≤ (17.33:ℝ)^2 := sq
    _ ≤ 0.052*5792 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left rt (by norm_num)

private theorem log_at_26 : log ((2:ℝ)^26) ≤ 19 := by
  rw [log_pow]
  norm_num
  linarith only [log_two_lt_d9]

private theorem ratio_at_26 : (log ((2:ℝ)^26))^2/sqrt ((2:ℝ)^26) ≤ 0.045 := by
  have low : 0 ≤ log ((2:ℝ)^26) := (log_pos (by norm_num : (1:ℝ) < (2:ℝ)^26)).le
  have sq := pow_le_pow_left₀ low log_at_26 2
  have rt : (8192:ℝ) ≤ sqrt ((2:ℝ)^26) := le_sqrt_of_sq_le (by norm_num)
  apply (div_le_iff₀ (by positivity : 0 < sqrt ((2:ℝ)^26))).mpr
  calc
    _ ≤ (19:ℝ)^2 := sq
    _ ≤ 0.045*8192 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left rt (by norm_num)

private theorem high_budget {x : ℝ} (hx : tailHeight ≤ x) :
    tailRadius x + log x/(20*sqrt x) ≤ tolerance x := by
  have xp : 0 < x := (by positivity : 0 < tailHeight).trans_le hx
  have rt := sqrt_pos.mpr xp
  have lower : 43 ≤ log x :=
    tailHeight_log_lower.trans (log_le_log (by positivity : 0 < tailHeight) hx)
  have lp : 0 < log x := by linarith only [lower]
  have atAnchor : (log tailHeight)^4/sqrt tailHeight ≤ 1 := by
    have lg : 0 ≤ log tailHeight := by linarith only [tailHeight_log_lower]
    have sq := pow_le_pow_left₀ lg tailHeight_log_upper 4
    apply (div_le_iff₀ (by positivity : 0 < sqrt tailHeight)).mpr
    calc
      _ ≤ (45:ℝ)^4 := sq
      _ ≤ 1*3000000000 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left anchor_sqrt (by norm_num)
  have ratio := (log_pow_div_sqrt (k:=4) (by decide) (by positivity : 0 < tailHeight)
    ((by norm_num : (2:ℝ)*(4:ℕ) ≤ 43).trans tailHeight_log_lower) hx).trans atAnchor
  calc
    _ = (3*log x+6)/(20*sqrt x) := by unfold tailRadius; ring
    _ ≤ log x/(5*sqrt x) := by
      have comp : (3*log x+6)/(20*sqrt x) ≤ (4*log x)/(20*sqrt x) :=
        div_le_div_of_nonneg_right (by linarith only [lower]) (by positivity)
      convert comp using 1
      ring
    _ ≤ tolerance x := by
      unfold tolerance
      apply (le_div_iff₀ (pow_pos lp 3)).mpr
      have eqn : (log x/(5*sqrt x))*(log x)^3 = ((log x)^4/sqrt x)/5 := by ring
      rw [eqn]
      linarith only [ratio]

private theorem near_budget {x : ℝ} (hx : lowerHeight ≤ x) (hi : x ≤ tailHeight) :
    1.95*nearRadius x + tailRadius tailHeight ≤ tolerance x := by
  have xp : 0 < x := (by positivity : 0 < lowerHeight).trans_le hx
  have rt := sqrt_pos.mpr xp
  have lg := log_near_lower hx
  have lp : 0 < log x := by linarith only [lg]
  have up := (log_le_log xp hi).trans tailHeight_log_upper
  have ratioNonneg : 0 ≤ (log x)^2/sqrt x := by positivity
  have tailScaled : tailRadius tailHeight*(log x)^3 ≤ (0.0000000016:ℝ)*45^3 :=
    mul_le_mul anchor_radius (pow_le_pow_left₀ lp.le up 3) (by positivity) (by norm_num)
  unfold tolerance
  apply (le_div_iff₀ (pow_pos lp 3)).mpr
  have form : (1.95*nearRadius x+tailRadius tailHeight)*(log x)^3 =
      (3.9-1.95/log x)*((log x)^2/sqrt x) + tailRadius tailHeight*(log x)^3 := by
    unfold nearRadius
    field_simp
    ring
  rw [form]
  rcases le_total x ((2:ℝ)^26) with first | later
  · have lcap := (log_le_log xp first).trans log_at_26
    have change := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.95) lp lcap
    have coefficient : 3.9-1.95/log x ≤ 3.8 := by linarith only [change]
    have ratio := (log_pow_div_sqrt (k:=2) (by decide) (by positivity : 0 < lowerHeight)
      ((by norm_num : (2:ℝ)*(2:ℕ) ≤ 17).trans lowerHeight_log) hx).trans ratio_at_25
    have product := mul_le_mul coefficient ratio ratioNonneg (by norm_num : (0:ℝ) ≤ 3.8)
    exact (add_le_add product tailScaled).trans (by norm_num)
  · have coefficient : 3.9-1.95/log x ≤ 3.9 := sub_le_self _ (by positivity)
    have ratio := (log_pow_div_sqrt (k:=2) (by decide) (by positivity : (0:ℝ) < (2:ℝ)^26)
      ((by norm_num : (2:ℝ)*(2:ℕ) ≤ 17).trans
        (log_near_lower (by norm_num [lowerHeight] : lowerHeight ≤ (2:ℝ)^26))) later).trans ratio_at_26
    have product := mul_le_mul coefficient ratio ratioNonneg (by norm_num : (0:ℝ) ≤ 3.9)
    exact (add_le_add product tailScaled).trans (by norm_num)

private theorem common_constant (tail : TailTheta) :
    ∃ C : ℝ, ∀ x : ℝ, tailHeight ≤ x → |shifted x-C| ≤ tailRadius x := by
  let S : Set ℝ := {u | ∃ t : ℝ, tailHeight ≤ t ∧ u = shifted t - tailRadius t}
  have nz : S.Nonempty := ⟨_, tailHeight, le_rfl, rfl⟩
  have cross (t x : ℝ) (ht : tailHeight ≤ t) (hx : tailHeight ≤ x) :
      shifted t-tailRadius t ≤ shifted x+tailRadius x := by
    rcases le_total t x with early | late
    · have h := (abs_le.mp (shifted_tail_bound tail ht early)).1
      linarith only [h, tailRadius_nonneg hx]
    · have h := (abs_le.mp (shifted_tail_bound tail hx late)).2
      linarith only [h, tailRadius_nonneg ht]
  have upper (x : ℝ) (hx : tailHeight ≤ x) : ∀ u∈S, u ≤ shifted x+tailRadius x := by
    rintro _ ⟨t, ht, rfl⟩
    exact cross t x ht hx
  refine ⟨sSup S, ?_⟩
  intro x hx
  have low := le_csSup (show BddAbove S from ⟨_, upper x hx⟩)
    (show shifted x-tailRadius x ∈ S from ⟨x, hx, rfl⟩)
  have high := csSup_le nz (upper x hx)
  exact abs_le.mpr ⟨by linarith only [high], by linarith only [low]⟩

/-- The joint sieve only needs the bound from `2^25`. Its constant is
the same limit of the centered reciprocal-prime sum at infinity. -/
theorem reciprocal_estimate_25 (root : ThetaRoot) (tail : TailTheta) :
    ∀ x : ℝ, lowerHeight ≤ x → |D x-mertens| ≤ tolerance x := by
  obtain ⟨C, hC⟩ := common_constant tail
  have estimate (x : ℝ) (hx : lowerHeight ≤ x) : |D x-C| ≤ tolerance x := by
    rcases le_total x tailHeight with earlier | later
    · exact (near_from_anchor root hx earlier (hC tailHeight le_rfl)).trans (near_budget hx earlier)
    · have eqn : D x-C = (shifted x-C)+g x*E x := by unfold shifted; ring
      rw [eqn]
      exact (abs_add_le _ _).trans ((add_le_add (hC x later) (tail_point_bound tail later)).trans (high_budget later))
  have limit := tendsto_of_high (fun x hx =>
    estimate x ((by norm_num [lowerHeight] : lowerHeight ≤ (767135587:ℝ)).trans hx))
  have same : mertens = C := limit.limUnder_eq
  simpa only [same] using estimate

end

end OppermannP2.JointDusart
