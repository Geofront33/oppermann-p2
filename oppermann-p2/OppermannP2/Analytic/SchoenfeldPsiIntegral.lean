import SchoenfeldRH.Explicit
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The smoothed Chebyshev estimate at kernel parameter one. -/

namespace OppermannP2.SchoenfeldPsiIntegral

open Complex Finset Filter MeasureTheory ArithmeticFunction Chebyshev
open scoped Topology
open SchoenfeldRH SchoenfeldRH.Explicit

noncomputable section

private theorem zero_pair_sum (rh : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ ≤ (Real.sqrt x + 1) / 20 := by
  let Z := {ρ : ℂ // riemannXi ρ = 0}
  let W (ρ : Z) := (analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖^2
  let C := Real.sqrt x + 1
  let F (ρ : Z) := (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ
  have ws : Summable W := summable_zero_inv_norm_sq rh
  have cpos : 0 ≤ C := by unfold C; positivity
  have hF (ρ : Z) : ‖F ρ‖ ≤ C * W ρ := by
    have line := riemannXi_zero_re_of_RH rh ρ.2
    have xp : 0 < x := by linarith
    have hn : ‖(x : ℂ) ^ (ρ : ℂ) - (x : ℂ) ^ (-(1 : ℂ))‖ ≤ C := by
      apply (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_cpow_eq_rpow_re_of_pos xp, line, Real.sqrt_eq_rpow]
      · rw [norm_cpow_eq_rpow_re_of_pos xp, neg_re, one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have hp := norm_sq_of_re_eq_half line
    have hq : ‖(ρ : ℂ) + 1‖ ^ 2 = 9 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, line]
      norm_num
      ring
    have pq : ‖(ρ : ℂ)‖ ≤ ‖(ρ : ℂ) + 1‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hp,hq])
    have pp : (0 : ℝ) < ‖(ρ : ℂ)‖^2 := by rw [hp]; positivity
    have hd : ‖(ρ : ℂ)‖^2 ≤ ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left pq (norm_nonneg _)
    dsimp only [F,W]
    unfold pairE
    simp only [ofReal_one, one_mul, norm_mul, Complex.norm_natCast, norm_div]
    calc
      _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) *
        (C / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)) := by gcongr
      _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (C / ‖(ρ : ℂ)‖^2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left cpos pp hd) (Nat.cast_nonneg _)
      _ = _ := by ring
  have fs := (ws.mul_left C).of_nonneg_of_le (fun ρ => norm_nonneg (F ρ)) hF
  calc
    _ ≤ ∑' ρ, ‖F ρ‖ := norm_tsum_le_tsum_norm fs
    _ ≤ ∑' ρ, C * W ρ := fs.tsum_le_tsum hF (ws.mul_left C)
    _ = C * (∑' ρ, W ρ) := tsum_mul_left
    _ ≤ C * (1 / 20) := mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le rh) cpos
    _ = _ := by unfold C; ring

private theorem trivial_pair_bound {x : ℝ} (hx : 1 ≤ x)
    (hs : Summable (fun k : ℕ => pairE x 1 (trivZero k))) :
    ‖∑' k : ℕ, pairE x 1 (trivZero k)‖ ≤ 1 := by
  have estimate (k : ℕ) :
      ‖pairE x 1 (trivZero k)‖ ≤ 1/(k+1 : ℝ)-1/(k+2 : ℝ) := by
    have xp : 0 < x := by linarith
    let r : ℝ := -(2 * ((k : ℝ) + 1))
    have rn : r ≤ -1 := by unfold r; linarith only [Nat.cast_nonneg (α := ℝ) k]
    rw [trivZero_eq_ofReal, pairE_ofReal xp, Complex.norm_real, Real.norm_eq_abs,
      one_mul, abs_div]
    change |x^r-x^(-1 : ℝ)| / |r*(r+1)| ≤ _
    have xs : x^r ≤ x^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx rn
    have rp : 0 < r*(r+1) := by unfold r; nlinarith only [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]
    have y : x^(-1:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    rw [abs_of_nonpos (sub_nonpos.mpr xs), abs_of_pos rp]
    calc
      _ ≤ 1/(r*(r+1)) :=
        div_le_div_of_nonneg_right (by linarith only [y, Real.rpow_nonneg xp.le r]) rp.le
      _ ≤ 1/((k+1 : ℝ)*(k+2 : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        unfold r
        nlinarith only [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]
      _ = _ := by field_simp; ring
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_of_sum_range_le fun n => ?_)
  calc
    _ ≤ ∑ k ∈ range n, (1/(k+1 : ℝ)-1/(k+2 : ℝ)) := sum_le_sum fun k _ => estimate k
    _ = 1 - 1/(n+1 : ℝ) := by
      rw [show (fun k : ℕ => (1/(k+1 : ℝ)-1/(k+2 : ℝ))) =
          (fun k : ℕ => 1/(k+1 : ℝ)-1/((↑(k+1) : ℝ)+1)) by
        funext k
        push_cast
        ring, Finset.sum_range_sub']
      norm_num
    _ ≤ 1 := sub_le_self _ (by positivity)

/-- Weighted prime-power error at an integer. The nontrivial zero contribution is bounded
by the full convergent sum of inverse squared norms. -/
theorem smoothed_error (rh : RiemannHypothesis)
    {n : ℕ} (hn : 4194304 ≤ n) :
    |(∑ k ∈ Ioo 0 n, (Λ k : ℝ) * (1 - (k : ℝ) / n)) - (n : ℝ)/2| ≤
      0.052 * Real.sqrt n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hne (k : ℕ) : trivZero k + ((1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at hr
    linarith only [hr, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨_, ht, eq⟩ := explicit_formula_mu n (by omega) 1 (Or.inl zero_lt_one) hne
  let Z := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℂ) * pairE (n : ℝ) 1 ρ
  let T := ∑' k : ℕ, pairE (n : ℝ) 1 (trivZero k)
  have pole : pairE (n : ℝ) 1 1 = (( ((n : ℝ)-(n : ℝ)⁻¹)/2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, pairE_ofReal hp]
    norm_num [Real.rpow_neg_one]
  have hr := congrArg Complex.re eq
  simp only [Real.rpow_one, pole, Real.rpow_neg_one, ← Complex.ofReal_mul, Complex.sub_re,
    Complex.ofReal_re] at hr
  change _ = ((n : ℝ)-(n : ℝ)⁻¹)/2 - Real.log (2 * Real.pi)*(1-(n : ℝ)⁻¹) -
    Z.re - T.re at hr
  have z := (Complex.abs_re_le_norm Z).trans (zero_pair_sum rh hx)
  have t := (Complex.abs_re_le_norm T).trans (trivial_pair_bound hx ht)
  have poleErr : |(-(n : ℝ)⁻¹/2) - Real.log (2 * Real.pi)*(1-(n : ℝ)⁻¹)| ≤ 2.5 := by
    have h0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have h2 := mul_nonneg log_two_pi_nonneg (sub_nonneg.mpr h1)
    have h3 := mul_le_mul log_two_pi_le_two (show 1-(n : ℝ)⁻¹ ≤ 1 by linarith)
      (sub_nonneg.mpr h1) (by norm_num : (0:ℝ) ≤ 2)
    rw [abs_of_nonpos (by linarith only [h0,h2])]
    linarith only [h1,h3]
  have hs : 2048 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le
    ((by norm_num : (2048 : ℝ)^2 ≤ 4194304).trans (by exact_mod_cast hn))
  rw [hr, show (((n : ℝ)-(n : ℝ)⁻¹)/2 - Real.log (2 * Real.pi)*(1-(n : ℝ)⁻¹) -
    Z.re - T.re - (n : ℝ)/2) = ((-(n : ℝ)⁻¹/2)-Real.log (2 * Real.pi)*(1-(n : ℝ)⁻¹) -
    Z.re - T.re) by ring]
  have budget := add_le_add (add_le_add poleErr z) t
  calc
    _ ≤ |(-(n : ℝ)⁻¹/2)-Real.log (2 * Real.pi)*(1-(n : ℝ)⁻¹)| + |Z.re| + |T.re| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ 2.5 + (Real.sqrt n + 1) / 20 + 1 := budget
    _ ≤ _ := by linarith only [hs]

/-- Primitive of the error in the Chebyshev prime-power sum. -/
def primitive (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (psi t-t)

theorem error_integrable (a b : ℝ) :
    IntervalIntegrable (fun t => psi t-t) volume a b :=
  psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)

private theorem psi_integral_nat (n : ℕ) :
    (∫ t in (0 : ℝ)..(n : ℝ), psi t) =
      ∑ k ∈ Ioc 0 n, (Λ k : ℝ) * ((n : ℝ)-k) := by
  let f (k : ℕ) (t : ℝ) := (Set.Ici (k : ℝ)).indicator (fun _ => (Λ k : ℝ)) t
  have ni : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have agree : (∫ t in (0 : ℝ)..(n : ℝ), psi t) =
      ∫ t in (0 : ℝ)..(n : ℝ), ∑ k ∈ Ioc 0 n, f k t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ni] at ht
    have fn : ⌊t⌋₊ ≤ n := by
      exact Nat.floor_le_of_le (by exact_mod_cast ht.2)
    rw [Chebyshev.psi]
    have filt : (Ioc 0 n).filter (fun k : ℕ => (k : ℝ) ≤ t) = Ioc 0 ⌊t⌋₊ := by
      ext k
      simp only [mem_filter, mem_Ioc, Nat.le_floor_iff ht.1]
      constructor
      · rintro ⟨⟨h, _⟩, j⟩
        exact ⟨h,j⟩
      · rintro ⟨h,j⟩
        exact ⟨⟨h,((Nat.le_floor_iff ht.1).mpr j).trans fn⟩,j⟩
    simp only [f, Set.indicator, Set.mem_Ici, ← Finset.sum_filter, filt]
  have fi (k : ℕ) : IntervalIntegrable (f k) volume 0 n := by
    have h : IntegrableOn (fun _ : ℝ => (Λ k : ℝ)) (Set.uIoc 0 (n : ℝ)) :=
      intervalIntegrable_iff.mp intervalIntegrable_const
    exact intervalIntegrable_iff.mpr (h.indicator measurableSet_Ici)
  have one (k : ℕ) (k0 : 0 < k) (kn : k ≤ n) :
      (∫ t in (0 : ℝ)..(n : ℝ), f k t) = (Λ k : ℝ) * ((n : ℝ)-k) := by
    have order : (k : ℝ) ≤ n := by exact_mod_cast kn
    have set : Set.Ici (k : ℝ) ∩ Set.Ioc (0 : ℝ) (n : ℝ) = Set.Icc (k : ℝ) n := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨l,_,r⟩
        exact ⟨l,r⟩
      · rintro ⟨l,r⟩
        exact ⟨l,(by exact_mod_cast k0 : (0:ℝ) < k).trans_le l,r⟩
    dsimp only [f]
    rw [intervalIntegral.integral_of_le ni, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, set, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le order, intervalIntegral.integral_const]
    simp [mul_comm]
  rw [agree, intervalIntegral.integral_finsetSum (fun k _ => fi k)]
  exact sum_congr rfl (fun k hk => one k (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2)

private theorem primitive_nat {n : ℕ} (hn : 1 ≤ n) :
    primitive n = (n : ℝ) *
      ((∑ k ∈ Ioo 0 n, (Λ k : ℝ) * (1 - (k : ℝ) / n)) - (n : ℝ)/2) := by
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have w := sum_Ioo_eq_sum_Ioc n hn 1
  simp only [Real.rpow_one] at w
  unfold primitive
  have ii : IntervalIntegrable (fun t : ℝ => t) volume 0 n :=
    continuous_id.intervalIntegrable ..
  rw [intervalIntegral.integral_sub (psi_mono.intervalIntegrable) ii,
    psi_integral_nat, integral_id, w, mul_sub, mul_sum]
  simp only [zero_pow (show 2 ≠ 0 by decide), sub_zero]
  rw [show ((n : ℝ)^2/2) = (n : ℝ)*((n : ℝ)/2) by ring]
  congr 1
  apply sum_congr rfl
  intro k _
  field_simp

private theorem psi_cap (x : ℝ) (x0 : 0 ≤ x) : psi x ≤ 5.4*x := by
  have h : Real.log 4+4 ≤ 5.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith only [Real.log_two_lt_d9]
  exact (psi_le_const_mul_self x0).trans (mul_le_mul_of_nonneg_right h x0)

/-- The integrated Chebyshev error is bounded on all real inputs from
2²² onward, with room for the last fractional unit. -/
theorem absolute_error (rh : RiemannHypothesis)
    {x : ℝ} (hx : 4194304 ≤ x) :
    |primitive x| ≤ 0.055*x*Real.sqrt x := by
  let n := ⌊x⌋₊
  have xp : 0 ≤ x := by linarith
  have left : (n : ℝ) ≤ x := Nat.floor_le xp
  have hright : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
  have nb : 4194304 ≤ n := (Nat.le_floor_iff xp).mpr (by exact_mod_cast hx)
  have add := intervalIntegral.integral_add_adjacent_intervals
    (error_integrable 0 n) (error_integrable n x)
  have nbound : |primitive n| ≤ 0.052*(n : ℝ)*Real.sqrt n := by
    rw [primitive_nat (by omega), abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
    exact (mul_le_mul_of_nonneg_left (smoothed_error rh nb) (Nat.cast_nonneg n)).trans_eq
      (by ring)
  have local_bound : |∫ t in (n : ℝ)..x, (psi t-t)| ≤ 5.4*x := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 5.4*x) (fun t ht => ?_)).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr left)]
      exact mul_le_of_le_one_right (by positivity) (by linarith only [hright])
    · rw [Set.uIoc_of_le left] at ht
      have tp := (Nat.cast_nonneg (α := ℝ) n).trans ht.1.le
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [psi_nonneg t, ht.2, xp],
        by linarith only [psi_cap t tp, ht.2, tp]⟩
  have hsr : 2048 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have widen : 0.052*(n : ℝ)*Real.sqrt n ≤ 0.052*x*Real.sqrt x := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left left (by norm_num)) (Real.sqrt_le_sqrt left)
      (Real.sqrt_nonneg _) (by positivity)
  change primitive n + (∫ t in (n : ℝ)..x, (psi t-t)) = primitive x at add
  rw [← add]
  calc
    _ ≤ |primitive n| + |∫ t in (n : ℝ)..x, (psi t-t)| := abs_add_le _ _
    _ ≤ 0.052*x*Real.sqrt x + 5.4*x := add_le_add (nbound.trans widen) local_bound
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsr xp, xp]

private theorem continuousWithin_psi {x : ℝ} (xp : 0 ≤ x) :
    ContinuousWithinAt psi (Set.Ici x) x := by
  let n := ⌊x⌋₊
  have right : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
  have floor : (n : ℝ) ≤ x := Nat.floor_le xp
  have small : Set.Iio ((n : ℝ)+1) ∈ 𝓝[Set.Ici x] x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds right)
  have eq : psi =ᶠ[𝓝[Set.Ici x] x] (fun _ => psi x) := by
    filter_upwards [small,self_mem_nhdsWithin] with t ht lo
    rw [psi_eq_psi_coe_floor t, psi_eq_psi_coe_floor x]
    have same : ⌊t⌋₊ = n := (Nat.floor_eq_iff (xp.trans lo)).mpr ⟨floor.trans lo,ht⟩
    rw [same]
  exact continuousWithinAt_const.congr_of_eventuallyEq eq rfl

private theorem primitive_derivative {x : ℝ} (xp : 0 ≤ x) :
    HasDerivWithinAt primitive (psi x-x) (Set.Ioi x) x := by
  have hr : HasDerivWithinAt primitive (psi x-x) (Set.Ici x) x := by
    apply intervalIntegral.integral_hasDerivWithinAt_right (t:=Set.Ioi x)
      (error_integrable 0 x)
    · exact (psi_mono.measurable.sub measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact ((continuousWithin_psi xp).mono Set.Ioi_subset_Ici_self).sub continuousWithinAt_id
  exact hr.mono Set.Ioi_subset_Ici_self

private theorem power_derivative {x : ℝ} (xp : 0 < x) :
    HasDerivAt (fun x => x*Real.sqrt x) (1.5*Real.sqrt x) x := by
  apply ((hasDerivAt_id x).mul (Real.hasDerivAt_sqrt xp.ne')).congr_deriv
  have hx := Real.sq_sqrt xp.le
  have hp := Real.sqrt_pos.mpr xp
  dsimp
  field_simp
  nlinarith only [hx]

private theorem weighted_primitive_upper {a b : ℝ}
    (amin : 4194304 ≤ a) (order : a ≤ b) {K K' F f : ℝ → ℝ}
    (der : ∀ t ∈ Set.uIcc a b, HasDerivAt K (K' t) t)
    (sign : ∀ t ∈ Set.uIcc a b, 0 ≤ K t ∧ K' t ≤ 0)
    (dint : IntervalIntegrable K' volume a b) (fint : IntervalIntegrable f volume a b)
    (fco : Continuous F) (fder : ∀ t, 0 ≤ t → HasDerivWithinAt F (f t) (Set.Ioi t) t)
    (fbound : ∀ t, 4194304 ≤ t → |F t| ≤ 0.055*t*Real.sqrt t) :
    (∫ t in a..b, K t*f t) ≤ 0.11*K a*a*Real.sqrt a +
      0.0825*(∫ t in a..b, K t*Real.sqrt t) := by
  let C : ℝ := 0.055
  let P (t : ℝ) := t*Real.sqrt t
  have leftset : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have rightset : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have pos {t : ℝ} (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le order] at ht
    linarith only [amin,ht.1]
  have kco : ContinuousOn K (Set.uIcc a b) := fun t ht =>
    (der t ht).continuousAt.continuousWithinAt
  have pco : Continuous P := continuous_id.mul Real.continuous_sqrt
  have hset {t : ℝ} (ht : t ∈ Set.Ioo (min a b) (max a b)) : t ∈ Set.uIcc a b :=
    ⟨ht.1.le, ht.2.le⟩
  have pb := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right kco
    fco.continuousOn
    (fun t ht => (der t (hset ht)).hasDerivWithinAt)
    (fun t ht => fder t (pos (hset ht)).le) dint fint
  have sint : IntervalIntegrable (fun t => 1.5*Real.sqrt t) volume a b :=
    (Real.continuous_sqrt.intervalIntegrable a b).const_mul 1.5
  have pp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt kco
    pco.continuousOn (fun t ht => der t (hset ht))
    (fun t ht => power_derivative (pos (hset ht))) dint
    sint
  have ph : C * (∫ t in a..b, K' t * P t) ≤ ∫ t in a..b, K' t * F t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on order
      ((dint.mul_continuousOn pco.continuousOn).const_mul C) (dint.mul_continuousOn fco.continuousOn)
    intro t ht
    have ht' : t ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le order]
    have range : 4194304 ≤ t := amin.trans ht.1
    have q : F t ≤ C*P t := (abs_le.mp (fbound t range)).2.trans_eq (by
      unfold C P
      ring)
    calc
      _ = K' t * (C*P t) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left q (sign t ht').2
  have bi : IntervalIntegrable (fun t => K t*f t) volume a b :=
    fint.continuousOn_mul kco
  rw [intervalIntegral.integral_add (dint.mul_continuousOn fco.continuousOn) bi] at pb
  have clean (t : ℝ) : K t*(1.5*Real.sqrt t) = 1.5*(K t*Real.sqrt t) := by ring
  rw [intervalIntegral.integral_add (dint.mul_continuousOn pco.continuousOn)
    (sint.continuousOn_mul kco),
    show (fun t => K t*(1.5*Real.sqrt t)) = (fun t => 1.5*(K t*Real.sqrt t)) from funext clean,
    intervalIntegral.integral_const_mul] at pp
  have upper : K b * F b ≤ C*(K b*P b) := by
    have q : F b ≤ C*P b := (abs_le.mp (fbound b (amin.trans order))).2.trans_eq
      (by unfold C P; ring)
    exact (mul_le_mul_of_nonneg_left q (sign b rightset).1).trans_eq (by ring)
  have lower : -(C*(K a*P a)) ≤ K a*F a := by
    have q : -(C*P a) ≤ F a := (show -(C*P a) = -(0.055*a*Real.sqrt a) by
      unfold C P
      ring).le.trans (abs_le.mp (fbound a amin)).1
    exact (show -(C*(K a*P a)) = K a*(-(C*P a)) by ring).le.trans
      (mul_le_mul_of_nonneg_left q (sign a leftset).1)
  have mulpp : C*((∫ t in a..b, K' t * P t) + 1.5*(∫ t in a..b, K t*Real.sqrt t)) =
      C*(K b*P b-K a*P a) := congrArg (C*·) pp
  have key : (∫ t in a..b, K t*f t) ≤ 2*C*(K a*P a)+
      1.5*C*(∫ t in a..b, K t*Real.sqrt t) := by
    dsimp [C] at mulpp ph upper lower ⊢
    linarith only [pb,mulpp,ph,upper,lower]
  refine key.trans_eq ?_
  unfold C P
  ring

/-- Transfer of the smoothed error through a positive decreasing density.
The terminal endpoint cancels against integration by parts. -/
theorem weighted_error_upper (rh : RiemannHypothesis) {a b : ℝ}
    (amin : 4194304 ≤ a) (order : a ≤ b) {K K' : ℝ → ℝ}
    (der : ∀ t ∈ Set.uIcc a b, HasDerivAt K (K' t) t)
    (sign : ∀ t ∈ Set.uIcc a b, 0 ≤ K t ∧ K' t ≤ 0)
    (dint : IntervalIntegrable K' volume a b) :
    (∫ t in a..b, K t*(psi t-t)) ≤ 0.11*K a*a*Real.sqrt a +
      0.0825*(∫ t in a..b, K t*Real.sqrt t) :=
  weighted_primitive_upper amin order der sign dint (error_integrable a b)
    (intervalIntegral.continuous_primitive error_integrable 0)
    (fun _ => primitive_derivative) (fun _ => absolute_error rh)

/-- The same directed budget holds for the other sign of the smoothed error. -/
theorem weighted_error_abs (rh : RiemannHypothesis) {a b : ℝ}
    (amin : 4194304 ≤ a) (order : a ≤ b) {K K' : ℝ → ℝ}
    (der : ∀ t ∈ Set.uIcc a b, HasDerivAt K (K' t) t)
    (sign : ∀ t ∈ Set.uIcc a b, 0 ≤ K t ∧ K' t ≤ 0)
    (dint : IntervalIntegrable K' volume a b) :
    |∫ t in a..b, K t*(psi t-t)| ≤ 0.11*K a*a*Real.sqrt a +
      0.0825*(∫ t in a..b, K t*Real.sqrt t) := by
  have upper := weighted_error_upper rh amin order der sign dint
  have lower := weighted_primitive_upper (F:=fun t => -primitive t)
    amin order der sign dint (error_integrable a b).neg
    (intervalIntegral.continuous_primitive error_integrable 0).neg
    (fun _ h => (primitive_derivative h).neg)
    (fun t h => by simpa only [abs_neg] using absolute_error rh h)
  change (∫ t in a..b, K t*(-(psi t-t))) ≤ _ at lower
  simp only [mul_neg, intervalIntegral.integral_neg] at lower
  exact abs_le.mpr ⟨by linarith only [lower],upper⟩

#print axioms smoothed_error
#print axioms absolute_error
#print axioms weighted_error_upper
#print axioms weighted_error_abs

end

end OppermannP2.SchoenfeldPsiIntegral
