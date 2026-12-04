import OppermannP2.Analytic.BrunHeightDecay

/-! Retain part of the faster height decay of the D6 and D7 summands. -/

namespace OppermannP2.BrunBudget

/-- Moving half of the fast mass to the next exponent is sound by the
arithmetic-geometric mean inequality. -/
theorem linear_components_decay {slow middle fast x y z : ℝ}
    (hslow : 0 ≤ slow) (hmiddle : 0 ≤ middle) (hfast : 0 ≤ fast)
    (geometric : middle^2 = slow*fast) (mass : 0 ≤ x+z) :
    middle*x+slow*y+middle*z ≤
      slow*(x+y+z-(x+z)/2)+fast*((x+z)/2) := by
  have geometric_bound : (2*middle)^2 ≤ (slow+fast)^2 := by
    nlinarith only [sq_nonneg (slow-fast),geometric]
  have product_le : 2*middle ≤ slow+fast :=
    (pow_le_pow_iff_left₀ (by positivity) (add_nonneg hslow hfast) (by decide : 2 ≠ 0)).mp
      geometric_bound
  have scaled := mul_le_mul_of_nonneg_right product_le mass
  nlinarith only [scaled]

private theorem sqrt_le_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    Real.sqrt u ≤ (u+v^2)/(2*v) := by
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [sq_nonneg (Real.sqrt u-v),Real.sq_sqrt hu]

/-- The square-root tangent moves a portion of the fast squared mass to
the next exponent while allowing an outward rounding of the reference norm. -/
theorem quadratic_components_decay {slow middle fast x y z norm : ℝ}
    (hslow : 0 < slow) (hnorm : 0 < norm) (geometric : middle^2 = slow*fast)
    (norm_bound : x^2+y^2+z^2 ≤ norm^2) :
    Real.sqrt ((middle*x)^2+(slow*y)^2+(middle*z)^2) ≤
      slow*(norm-(x^2+z^2)/(2*norm))+fast*((x^2+z^2)/(2*norm)) := by
  have square_bound :
      (middle*x)^2+(slow*y)^2+(middle*z)^2 ≤
        (slow*norm)^2-slow*(slow-fast)*(x^2+z^2) := by
    simp only [mul_pow,geometric]
    nlinarith only [mul_le_mul_of_nonneg_left norm_bound (sq_nonneg slow)]
  calc
    _ ≤ (((middle*x)^2+(slow*y)^2+(middle*z)^2)+(slow*norm)^2)/(2*(slow*norm)) :=
      sqrt_le_tangent (by positivity) (mul_pos hslow hnorm)
    _ ≤ (((slow*norm)^2-slow*(slow-fast)*(x^2+z^2))+(slow*norm)^2)/(2*(slow*norm)) :=
      div_le_div_of_nonneg_right (add_le_add square_bound le_rfl) (by positivity)
    _ = _ := by
      field_simp [hslow.ne',hnorm.ne']
      ring

/-- An upper bound for the total anchored mass and a lower bound for its
fast portion suffice to transport the charge. -/
theorem dual_decay_of_bounds {slow fast total cap part lower : ℝ} (hs : 0 ≤ slow)
    (decay : fast ≤ slow) (total_bound : total ≤ cap) (part_bound : lower ≤ part) :
    slow*(total-part)+fast*part ≤ slow*(cap-lower)+fast*lower := by
  have total := mul_le_mul_of_nonneg_left total_bound hs
  have portion := mul_le_mul_of_nonneg_left part_bound (sub_nonneg.mpr decay)
  nlinarith only [total,portion]

/-- Exact dependence on the quarter score for the diagonal, positive and
negative powers common to D6 and D7. -/
theorem component_powers_height (p t b a₀ a : ℕ) :
    binaryPower ((diagonalNumerator p t b a:ℝ)/8) =
      binaryPower (-((a:ℝ)-a₀)/8)*binaryPower ((diagonalNumerator p t b a₀:ℝ)/8) ∧
    binaryPower ((positiveNumerator p t b a:ℝ)/32) =
      binaryPower (-3*((a:ℝ)-a₀)/32)*binaryPower ((positiveNumerator p t b a₀:ℝ)/32) ∧
    binaryPower ((negativeNumerator p t b a:ℝ)/32) =
      binaryPower (-5*((a:ℝ)-a₀)/32)*binaryPower ((negativeNumerator p t b a₀:ℝ)/32) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold binaryPower
    rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    congr 1
    simp only [diagonalNumerator,positiveNumerator,negativeNumerator]
    push_cast
    ring

/-- The middle height multiplier is the geometric mean of the two
multipliers used in the dual bound. -/
theorem height_component_factors {d : ℝ} (hd : 0 ≤ d) :
    binaryPower (-5*d/8) ≤ binaryPower (-3*d/8) ∧
      binaryPower (-d/2)^2 = binaryPower (-3*d/8)*binaryPower (-5*d/8) := by
  unfold binaryPower
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd])
  · rw [pow_two,← Real.rpow_add (by norm_num : 0 < (2:ℝ)),
      ← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    congr 1
    ring

private theorem binary_power_eighth_bound {m : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (rate : 1/(2:ℝ)^m ≤ q^8) (d : ℕ) :
    binaryPower (-(m:ℝ)*d/8) ≤ q^d := by
  have base : binaryPower (-(m:ℝ)/8) ≤ q := by
    apply (pow_le_pow_iff_left₀ (binaryPower_pos _).le hq (by decide : 8 ≠ 0)).mp
    unfold binaryPower
    rw [← Real.rpow_natCast ((2:ℝ)^(-(m:ℝ)/8)) 8,
      ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    rw [show (-(m:ℝ)/8)*(8:ℕ) = -(m:ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast,inv_eq_one_div]
    exact rate
  have powers := pow_le_pow_left₀ (binaryPower_pos _).le base d
  convert powers using 1
  unfold binaryPower
  rw [← Real.rpow_natCast ((2:ℝ)^(-(m:ℝ)/8)) d,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  congr 1
  ring

/-- Simple rational upper bounds for both powers at an integer height. -/
theorem dual_height_power_bounds (d : ℕ) :
    binaryPower (-3*(d:ℝ)/8) ≤ (193/250:ℝ)^d ∧
      binaryPower (-5*(d:ℝ)/8) ≤ (13/20:ℝ)^d := by
  constructor
  · exact binary_power_eighth_bound (m:=3) (by norm_num) (by norm_num) d
  · exact binary_power_eighth_bound (m:=5) (by norm_num) (by norm_num) d

#print axioms linear_components_decay
#print axioms quadratic_components_decay
#print axioms dual_decay_of_bounds
#print axioms component_powers_height
#print axioms height_component_factors
#print axioms dual_height_power_bounds

end OppermannP2.BrunBudget
