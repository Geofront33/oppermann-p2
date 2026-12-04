module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

/-! The two adjacent product bits share a weighted occupancy budget.
This is the concrete D6 discount used by the divisibility profiles. -/

namespace OppermannP2.PairOccupancy

open Real

private theorem sqrt_pair_bound {x y r budget : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hxy : x+y ≤ budget) :
    √x + r*√y ≤ √(1+r^2)*√budget := by
  have hb : 0 ≤ budget := (add_nonneg hx hy).trans hxy
  have hcoef : 0 ≤ 1+r^2 := by positivity
  rw [← Real.sqrt_mul hcoef]
  apply (Real.le_sqrt (by positivity) (mul_nonneg hcoef hb)).2
  calc
    _ ≤ (1+r^2)*((√x)^2 + (√y)^2) := by nlinarith [sq_nonneg (r*√x-√y)]
    _ = (1+r^2)*(x+y) := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy hcoef

private theorem sqrt_two_lower : (707/500:ℝ) ≤ √2 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem sqrt_two_upper : √2 ≤ (283/200:ℝ) :=
  (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

private theorem sqrt_three_upper : √3 ≤ (1733/1000:ℝ) :=
  (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

private theorem sqrt_budget_half {b : ℝ} :
    √b = √2*√(b/2) := by
  rw [←Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  congr 1
  ring

private theorem sqrt_two_times_sqrt_budget {b : ℝ} :
    √2*√b = 2*√(b/2) := by
  rw [sqrt_budget_half (b := b), ←mul_assoc, ←pow_two, Real.sq_sqrt (by norm_num)]

/-- The square-root term when the high-bit coefficient is twice the low
coefficient. The joint bound is stronger than adding the two separate bounds. -/
theorem sqrt_double {lo hi budget : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (occupied : lo+2*hi ≤ budget) :
    √lo+2*√hi ≤ (18/25:ℝ)*(√budget+2*√(budget/2)) := by
  have h := sqrt_pair_bound (y := 2*hi) (r := √2) hlo (by positivity)
    (Real.sqrt_nonneg 2) occupied
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), ←mul_assoc, ←pow_two,
    Real.sq_sqrt (by norm_num), show (1:ℝ)+2 = 3 by norm_num] at h
  have hcoef : √3 ≤ (18/25:ℝ)*(1+√2) := by
    linarith only [sqrt_two_lower,sqrt_three_upper]
  calc
    _ ≤ √3*√budget := h
    _ ≤ ((18/25:ℝ)*(1+√2))*√budget :=
      mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = _ := by rw [← sqrt_two_times_sqrt_budget]; ring

/-- The square-root term when the high-bit coefficient has ratio √2. -/
theorem sqrt_sqrt_two {lo hi budget : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (occupied : lo+2*hi ≤ budget) :
    √lo+√2*√hi ≤ (18/25:ℝ)*(√budget+√2*√(budget/2)) := by
  have h := sqrt_pair_bound (y := 2*hi) (r := 1) hlo (by positivity)
    (by norm_num) occupied
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))] at h
  norm_num at h
  have hcoef : √2 ≤ (18/25:ℝ)*2 := by linarith only [sqrt_two_upper]
  calc
    _ ≤ √2*√budget := h
    _ ≤ ((18/25:ℝ)*2)*√budget := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = _ := by rw [← sqrt_budget_half]; ring

/-- The linear term in the orientation with the product axis expanded. -/
theorem linear_double {lo hi budget : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (occupied : lo+2*hi ≤ budget) :
    lo+2*hi ≤ (18/25:ℝ)*(budget+2*(budget/2)) := by
  have hb := (add_nonneg hlo (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hhi)).trans occupied
  linarith only [occupied,hb]

private theorem fourth_root_mul {t : ℝ} (ht : 0 ≤ t) :
    (2:ℝ)^(1/4:ℝ)*(2*t)^(3/4:ℝ) = 2*t^(3/4:ℝ) := by
  rw [Real.mul_rpow (by norm_num) ht, ←mul_assoc, ←Real.rpow_add (by norm_num),
    show (1/4:ℝ)+3/4=1 by norm_num, Real.rpow_one]

private theorem three_quarters_pair_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(3/4:ℝ)+(2:ℝ)^(1/4:ℝ)*y^(3/4:ℝ) ≤ (x+y)^(3/4:ℝ)*(3:ℝ)^(1/4:ℝ) := by
  let f : Fin 2 → ℝ := fun i => if i=0 then x^(3/4:ℝ) else y^(3/4:ℝ)
  let g : Fin 2 → ℝ := fun i => if i=0 then 1 else (2:ℝ)^(1/4:ℝ)
  have hpq : (4/3:ℝ).HolderConjugate 4 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g) hpq
    (fun i _ => by fin_cases i <;> simp [f] <;> positivity)
    (fun i _ => by
      fin_cases i
      · simp [g]
      · simp [g]
        positivity)
  have fx : (x^(3/4:ℝ))^(4/3:ℝ) = x := by rw [←Real.rpow_mul hx]; norm_num
  have fy : (y^(3/4:ℝ))^(4/3:ℝ) = y := by rw [←Real.rpow_mul hy]; norm_num
  have g₂ : ((2:ℝ)^(1/4:ℝ))^(4:ℝ) = 2 := by
    rw [←Real.rpow_mul (by norm_num)]
    norm_num
  simp only [Fin.sum_univ_two, f, g, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), fy, g₂] at h
  norm_num at h ⊢
  rw [fx] at h
  simpa only [mul_comm] using h

private theorem fourth_root_three_upper : (3:ℝ)^(1/4:ℝ) ≤ 7/5 := by
  have rwroot : (3:ℝ)^(1/4:ℝ) = √(√3) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ←Real.rpow_mul (by norm_num)]
    norm_num
  rw [rwroot]
  apply (Real.sqrt_le_left (by norm_num)).2
  apply (Real.sqrt_le_left (sq_nonneg _)).2
  norm_num

/-- The three-quarter power term in the orientation with the product
axis expanded. -/
theorem three_quarters_double {lo hi budget : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (occupied : lo+2*hi ≤ budget) :
    lo^(3/4:ℝ)+2*hi^(3/4:ℝ) ≤
      (18/25:ℝ)*(budget^(3/4:ℝ)+2*(budget/2)^(3/4:ℝ)) := by
  have hb := (add_nonneg hlo (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hhi)).trans occupied
  have r := three_quarters_pair_bound (y := 2*hi) hlo (by positivity)
  rw [fourth_root_mul hhi] at r
  have h₁ : (lo+2*hi)^(3/4:ℝ) ≤ budget^(3/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) occupied (by norm_num)
  have h₂ : (1:ℝ) ≤ 2^(1/4:ℝ) := by
    calc
      1 = (1:ℝ)^(1/4:ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have cap : (3:ℝ)^(1/4:ℝ) ≤ (18/25:ℝ)*(1+2^(1/4:ℝ)) := by
    linarith only [h₂,fourth_root_three_upper]
  have eq : (2:ℝ)^(1/4:ℝ)*budget^(3/4:ℝ) = 2*(budget/2)^(3/4:ℝ) := by
    have h := fourth_root_mul (t := budget/2) (by positivity)
    rwa [show 2*(budget/2)=budget by ring] at h
  calc
    _ ≤ (lo+2*hi)^(3/4:ℝ)*(3:ℝ)^(1/4:ℝ) := r
    _ ≤ budget^(3/4:ℝ)*(3:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ budget^(3/4:ℝ)*((18/25:ℝ)*(1+2^(1/4:ℝ))) :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by rw [←eq]; ring

/-- The diagonal, positive moment, and negative moment together when the
fixed prime axis is expanded. The other axis occupies two product bits. -/
theorem prime_axis_expanded {lo hi budget diagonal positive negative : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (occupied : lo+2*hi ≤ budget)
    (hd : 0 ≤ diagonal) (hp : 0 ≤ positive) (hn : 0 ≤ negative) :
    (diagonal+positive+negative)*√lo+(2*diagonal+√2*positive+2*negative)*√hi ≤
      (18/25:ℝ)*((diagonal+positive+negative)*√budget+
        (2*diagonal+√2*positive+2*negative)*√(budget/2)) := by
  have h := sqrt_double hlo hhi occupied
  have h' := sqrt_sqrt_two hlo hhi occupied
  linarith only [mul_le_mul_of_nonneg_left h hd, mul_le_mul_of_nonneg_left h' hp,
    mul_le_mul_of_nonneg_left h hn]

/-- The same discount when the product axis itself is expanded. The
three density powers are 1/2, 1, and 3/4 respectively. -/
theorem product_axis_expanded {lo hi budget diagonal positive negative : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (occupied : lo+2*hi ≤ budget)
    (hd : 0 ≤ diagonal) (hp : 0 ≤ positive) (hn : 0 ≤ negative) :
    diagonal*√lo+positive*lo+negative*lo^(3/4:ℝ)+
      (√2*diagonal*√hi+2*positive*hi+2*negative*hi^(3/4:ℝ)) ≤
      (18/25:ℝ)*(diagonal*√budget+positive*budget+negative*budget^(3/4:ℝ)+
        (√2*diagonal*√(budget/2)+2*positive*(budget/2)+2*negative*(budget/2)^(3/4:ℝ))) := by
  linarith only [mul_le_mul_of_nonneg_left (sqrt_sqrt_two hlo hhi occupied) hd,
    mul_le_mul_of_nonneg_left (linear_double hlo hhi occupied) hp,
    mul_le_mul_of_nonneg_left (three_quarters_double hlo hhi occupied) hn]

/-- The geometric multiplier for the lower divisor bits. -/
theorem prefix_multiplier :
    (18/25:ℝ)*√2/(1-(√2)⁻¹) < 7/2 := by
  have hs : 1 < √(2:ℝ) := by linarith only [sqrt_two_lower]
  have sq : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have den : 1-(√(2:ℝ))⁻¹ ≠ 0 := by
    have hi := inv_lt_one_of_one_lt₀ hs
    linarith only [hi]
  have he : √(2:ℝ)/(1-(√(2:ℝ))⁻¹) = 2+2*√2 := by
    apply (div_eq_iff den).mpr
    field_simp [show √(2:ℝ) ≠ 0 by linarith only [hs]]
    nlinarith only [sq]
  rw [mul_div_assoc, he]
  linarith only [sqrt_two_upper]

end OppermannP2.PairOccupancy
