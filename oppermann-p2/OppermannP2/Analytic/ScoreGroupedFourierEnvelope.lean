import OppermannP2.Analytic.ScoreGroupedFourierTail
import OppermannP2.Analytic.FourierBucketBounds

/-! Scalar estimates comparing actual comparison coefficients and shift
weights with the outward integer generators. -/

namespace OppermannP2.ScoreGroupedFourierEnvelope

open Real LegendreP2.Comparison.Half ScoreGroupedFourierArithmetic
open private modeBound mode_le from OppermannP2.Analytic.ScoreTieFourierCost

/-- An outward integer rounded ratio is an upper bound in real units. -/
theorem roundUp_le_cast (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ roundUp a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  have eq := Nat.mod_add_div (a+b-1) b
  have rem := Nat.mod_lt (a+b-1) hb
  have h : a ≤ roundUp a b * b := by
    unfold roundUp
    rw [Nat.mul_comm]
    omega
  exact_mod_cast h

/-- The directed fraction before rounding an individual ordinary mode. -/
noncomputable def pointUpper (k : ℕ) : ℝ :=
  100000 / (314159*(k:ℝ)) + 9*(k:ℝ) / (10*(minCycle:ℝ)^2)

theorem pointUpper_le_rounded (k : ℕ) (hk : 0 < k) :
    pointUpper k ≤ (pointCoefficient k : ℝ)/coefficientScale := by
  have a := roundUp_le_cast (coefficientScale*100000) (314159*k) (by positivity)
  have b := roundUp_le_cast (coefficientScale*9*k) (10*minCycle^2) (by norm_num [minCycle])
  push_cast at a b
  unfold pointUpper pointCoefficient
  apply (le_div_iff₀ (by norm_num [coefficientScale])).2
  rw [Nat.cast_add]
  convert add_le_add a b using 1 <;> ring

/-- The unrounded reciprocal-plus-linear envelope for a positive half-cycle mode. -/
theorem ordinary_point {D k : ℕ} [NeZero D] (padding : 1390000 ≤ D) (hk : 0 < k) (hi : k ≤ D) :
    ‖coeff D (k : ZMod (2*D))‖ ≤ pointUpper k := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have d : (1390000:ℝ) ≤ D := by exact_mod_cast padding
  have a : (1:ℝ)/k/π ≤ 100000/(314159*(k:ℝ)) := calc
    _ ≤ (1:ℝ)/k/3.14159 := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_d6])
    _ = _ := by field_simp; ring
  have b : π*(k:ℝ)/(14*(D:ℝ)^2) ≤ 9*(k:ℝ)/(10*(minCycle:ℝ)^2) := calc
    _ ≤ 3.141593*(k:ℝ)/(14*(1390000:ℝ)^2) := by
      gcongr
      exact Real.pi_lt_d6.le
    _ = (3.141593/(14*(1390000:ℝ)^2)) * k := by ring
    _ ≤ (9/(10*(minCycle:ℝ)^2)) * k := by
      apply mul_le_mul_of_nonneg_right _ kp.le
      norm_num [minCycle]
    _ = _ := by ring
  refine (mode_le hk hi).trans ?_
  unfold modeBound oddMass pointUpper
  split_ifs
  · simpa only [one_div] using add_le_add a b
  · simp only [zero_div, zero_add]
    unfold minCycle
    positivity

theorem ordinary_point_integer {D k : ℕ} [NeZero D] (padding : 1390000 ≤ D) (hk : 0 < k) (hi : k ≤ D) :
    ‖coeff D (k : ZMod (2*D))‖ ≤ (pointCoefficient k : ℝ)/coefficientScale :=
  (ordinary_point padding hk hi).trans (pointUpper_le_rounded k hk)

/-- Upper envelope for one box before the final square for a complete
triangle. The coefficient `704` preserves the physical (D/W) ratio. -/
theorem shift_point {D W k : ℕ} (padding : 1390000 ≤ D) (width : 1260 ≤ W)
    (ratio : 2*(D:ℝ) ≤ 704*π*W) (hk : 0 < k) (hi : k ≤ D) :
    ((W:ℝ)*sin (π*k/(2*D)))⁻¹ ≤ 704/(k:ℝ) + 9*(k:ℝ)/(10*1260*minCycle) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have dk : (k:ℝ) ≤ D := by exact_mod_cast hi
  have d : (1390000:ℝ) ≤ D := by exact_mod_cast padding
  have wp : (1260:ℝ) ≤ W := by exact_mod_cast width
  have dp : (0:ℝ) < D := by linarith
  have wpos : (0:ℝ) < W := by linarith
  let x : ℝ := π*k/(2*D)
  have xpos : 0 < x := by dsimp only [x]; positivity
  have xb : x ≤ π/2 := by
    dsimp only [x]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left dk Real.pi_pos.le]
  have piSq : π^2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have inv := div_le_div_of_nonneg_right (ScoreTie.inv_sin_le xpos xb piSq) wpos.le
  have first : (2*(D:ℝ))/(π*W)/(k:ℝ) ≤ 704/(k:ℝ) :=
    div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 (by linarith [ratio])) kp.le
  have second : (2*π/7) * k / ((W:ℝ)*(2*D)) ≤ 9*(k:ℝ)/(10*1260*minCycle) := calc
    _ ≤ (0.9:ℝ) * k / (1260*(minCycle:ℝ)) := by
      have hh : (minCycle:ℝ) ≤ 2 * (D:ℝ) := by norm_num [minCycle]; linarith only [d]
      have mp : (0:ℝ) < minCycle := by norm_num [minCycle]
      apply div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6]) kp.le)
        (mul_pos (by norm_num) mp)
      exact mul_le_mul wp hh mp.le wpos.le
    _ = _ := by ring
  calc
    _ = (sin x)⁻¹ / (W:ℝ) := by dsimp only [x]; ring
    _ ≤ _ := inv
    _ = (2*(D:ℝ))/(π*W)/(k:ℝ) + (2*π/7) * k / ((W:ℝ)*(2*D)) := by
      dsimp only [x]
      field_simp
    _ ≤ _ := add_le_add first second

/-- The distance interval of one grouped sum-frequency address. -/
def windowLo (g : OrdinaryCount) (i : ℕ) : ℕ :=
  blockWidth * (max i (windowCenter g)-min i (windowCenter g))-gateCount g*(blockWidth/2)

def windowHi (g : OrdinaryCount) (i : ℕ) : ℕ :=
  blockWidth * (max i (windowCenter g)-min i (windowCenter g))+gateCount g*(blockWidth/2)

private theorem square_rounded {n r : ℕ} {x : ℝ} (hr : 0 < r) (hx : x ≤ (n:ℝ)/r) (xn : 0 ≤ x) :
    x^2 ≤ (roundUp (n*n) r : ℝ)/r := by
  have rp : (0:ℝ) ≤ r := Nat.cast_nonneg r
  calc
    _ ≤ ((n:ℝ)/r)^2 := pow_le_pow_left₀ xn hx _
    _ = (((n*n:ℕ):ℝ)/r)/r := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (roundUp_le_cast _ _ hr) rp

private theorem round_window_power {n r : ℕ} {x : ℝ} (tv : Bool)
    (hr : 0 < r) (hx : x ≤ (n:ℝ)/r) (xn : 0 ≤ x) :
    x^(if tv then 1 else 2 : ℕ) ≤ ((if tv then n else roundUp (n*n) r : ℕ):ℝ)/r := by
  cases tv
  · exact square_rounded hr hx xn
  · simpa only [ite_true, pow_one] using hx

private theorem round_window_interval (scale recur linear denom lo hi k : ℕ) (x : ℝ)
    (rn : 0 < scale) (dn : 0 < denom) (hl : lo ≤ k) (hh : k ≤ hi) (x1 : x ≤ 1)
    (decay : 0 < k → x ≤ (recur:ℝ)/k+(linear:ℝ)*k/denom) :
    x ≤ ((if lo = 0 then scale else
      min scale (roundUp (scale*recur) lo + roundUp (scale*linear*hi) denom) : ℕ):ℝ)/scale := by
  have rp : (0:ℝ) < scale := by exact_mod_cast rn
  split_ifs with lz
  · rw [div_self rp.ne']
    exact x1
  have lp : 0 < lo := Nat.pos_of_ne_zero lz
  have a := roundUp_le_cast (scale*recur) lo lp
  have b := roundUp_le_cast (scale*linear*hi) denom dn
  have bound : x ≤ (recur:ℝ)/lo + (linear:ℝ)*hi/denom :=
    (decay (lp.trans_le hl)).trans (add_le_add
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast lp) (by exact_mod_cast hl))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)))
  apply (le_div_iff₀ rp).2
  rw [Nat.cast_min, Nat.cast_add]
  refine le_min ((mul_le_mul_of_nonneg_right x1 rp.le).trans_eq (one_mul _)) ?_
  have bb := mul_le_mul_of_nonneg_right bound rp.le
  push_cast at a b
  exact bb.trans (by convert add_le_add a b using 1 <;> ring)

/-- Round the reciprocal and linear terms only once for the whole
sum-frequency window, then square only for a complete triangle. -/
theorem window_block_integer (g : OrdinaryCount) (i k : ℕ) (tv : Bool) (x : ℝ)
    (inside : i ≤ targetDigit g) (lo : windowLo g i ≤ k) (hi : k ≤ windowHi g i)
    (xn : 0 ≤ x) (x1 : x ≤ 1)
    (decay : 0 < k → x ≤ 704/(k:ℝ)+9*(k:ℝ)/(10*1260*minCycle)) :
    x^(if tv then 1 else 2 : ℕ) ≤ (windowCoeff g tv i : ℝ)/shiftScale := by
  let R := shiftScale
  have rp : 0 < R := by norm_num [R, shiftScale]
  have dn : 0 < 10*1260*minCycle := by norm_num [minCycle]
  have base := round_window_interval R 704 9 (10*1260*minCycle) (windowLo g i) (windowHi g i) k x
    rp dn lo hi x1 (by
      intro hk
      have hd := decay hk
      norm_num at hd ⊢
      exact hd)
  have hx : x ≤ (shiftNumerator g i : ℝ)/R := by
    have hinside : i ≤ 2*windowCenter g := inside
    by_cases hz : windowLo g i = 0
    · have hzero : blockWidth * (max i (windowCenter g)-min i (windowCenter g)) -
          gateCount g*(blockWidth/2) = 0 := hz
      simpa only [shiftNumerator, hinside, ite_true, beq_iff_eq, hz, hzero, R] using base
    · have hzero : ¬ blockWidth * (max i (windowCenter g)-min i (windowCenter g)) -
          gateCount g*(blockWidth/2) = 0 := hz
      simpa only [shiftNumerator, hinside, ite_true, beq_iff_eq, hz, hzero, ite_false, windowLo, windowHi, R]
        using base
  have h := round_window_power tv rp hx xn
  cases tv
  · simpa only [windowCoeff, Bool.false_eq_true, ite_false, windowPair] using h
  · simpa only [windowCoeff, ite_true, windowPair] using h

/-- Integer endpoint widths of the four score bands, in units of `L`. -/
def widthMultiplier (band : Band) : ℕ := ![4,6,10,18] band

theorem band_width_slope (band : Band) (maxWidth : ℕ) {L D : ℝ}
    (height : 1260 ≤ L) (padding : 1104*L ≤ D)
    (width : (maxWidth:ℝ) ≤ widthMultiplier band*L+2) :
    π*(maxWidth:ℝ)/D ≤ (ScoreGroupedFourierArithmetic.slope band:ℝ)/10000 := by
  have p : 0 < D := by linarith
  have top : π*(maxWidth:ℝ) ≤ 3.141593 * (widthMultiplier band*L+2) :=
    mul_le_mul Real.pi_lt_d6.le width (Nat.cast_nonneg _) (by norm_num)
  apply (div_le_iff₀ p).2
  fin_cases band <;> norm_num [widthMultiplier, ScoreGroupedFourierArithmetic.slope] at top ⊢ <;> linarith only [top, padding, height]

/-- The rounding margins in the common padding preserve the bound `704`. -/
theorem padding_window_ratio {L D W : ℝ} (height : 1260 ≤ L)
    (padding : D ≤ 1104*L+1) (window : L ≤ W) : 2*D ≤ 704*π*W := by
  have pw : 0 ≤ W := by linarith
  have p := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le pw
  linarith only [p, height, padding, window]

/-- The directed rounded narrow-interval coefficient at one mode. -/
theorem interval_point_integer {D k : ℕ} [NeZero D] (band : Band)
    (padding : 1390000 ≤ D) (hk : 0 < k) (hi : k ≤ D) (r : ℝ)
    (rBound : r ≤ (ScoreGroupedFourierArithmetic.slope band:ℝ)/10000) :
    ‖coeff D (k : ZMod (2*D))‖ * min 2 (r*k) ≤
      (roundUp (pointCoefficient k * min 20000 (ScoreGroupedFourierArithmetic.slope band*k)) 10000 : ℝ) /
        coefficientScale := by
  let s := ScoreGroupedFourierArithmetic.slope band
  let m := min 20000 (s*k)
  have hq : (0:ℝ) < coefficientScale := by norm_num [coefficientScale]
  have kin : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have bound : min 2 (r*k) ≤ (m:ℝ)/10000 := by
    have mulb := mul_le_mul_of_nonneg_right rBound kin
    have step : r*(k:ℝ) ≤ ((s*k:ℕ):ℝ)/10000 := by
      rw [Nat.cast_mul]
      simpa only [div_mul_eq_mul_div, s] using mulb
    apply (le_div_iff₀ (by norm_num)).2
    unfold m
    rw [Nat.cast_min]
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_right (min_le_left (2:ℝ) (r*k)) (by norm_num : (0:ℝ) ≤ 10000)
      norm_num at h ⊢
      exact h
    · exact (le_div_iff₀ (by norm_num)).1 ((min_le_right _ _).trans step)
  calc
    _ ≤ ‖coeff D (k : ZMod (2*D))‖ * ((m:ℝ)/10000) :=
      mul_le_mul_of_nonneg_left bound (norm_nonneg _)
    _ ≤ ((pointCoefficient k : ℝ)/coefficientScale)*((m:ℝ)/10000) :=
      mul_le_mul_of_nonneg_right (ordinary_point_integer padding hk hi) (by positivity)
    _ = ((((pointCoefficient k*m:ℕ):ℝ)/10000)/coefficientScale) := by
      rw [Nat.cast_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (roundUp_le_cast _ _ (by norm_num)) hq.le

end OppermannP2.ScoreGroupedFourierEnvelope
