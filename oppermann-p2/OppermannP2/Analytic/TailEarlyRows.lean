module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import LegendreP2.DusartReduction
public import LegendreP2.PrimeMass

@[expose] public section

namespace OppermannP2.TailEarlyRows

open Finset Real

/-- Integer quarter-bit score of the ordinary cutoff. -/
noncomputable def cutoffScore (L : ℝ) : ℕ := ⌈((62/125:ℝ)*L / log 2)⌉₊

theorem score_bounds {L : ℝ} (hl : 2490 ≤ L) (hu : L ≤ 8900) :
    1782 ≤ cutoffScore L ∧ cutoffScore L ≤ 6369 := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · have lower : 1781 < cutoffScore L := by
      apply (Nat.lt_ceil).mpr
      apply (lt_div_iff₀ l2).mpr
      norm_num
      linarith only [hl, log_two_lt_d9]
    omega
  · apply (Nat.ceil_le).mpr
    apply (div_le_iff₀ l2).mpr
    norm_num
    linarith only [hu, log_two_gt_d9]

/-- The later finite rows meet the stronger discrepancy bound at 3000. -/
theorem score_late_height {L : ℝ} (hle : 2157 ≤ cutoffScore L) : 3000 < L := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have h : 2156 < cutoffScore L := by omega
  have hr := (lt_div_iff₀ l2).mp (Nat.lt_ceil.mp h)
  norm_num at hr
  linarith only [hr, log_two_gt_d9]

/-- A10's normalization unit. -/
def unit : ℕ := 2^48

/-- The A10 integer model. The input arrays are outward bounds in units
of `2^48`, and `base` is the lower-side deviation. -/
def rowNumerator (base : ℕ) (mass deviation : ℕ → ℕ) : ℤ :=
  (((unit-base)*112/125 : ℕ):ℤ) -
    ∑ k ∈ range 1024, (((mass k*(unit+deviation k)) ⌈/⌉ unit:ℕ):ℤ)

private theorem qpos : 0 < (unit:ℝ) := by norm_num [unit]

private theorem gain_le {base : ℕ} (hb : base ≤ unit) :
    (((unit-base)*112/125:ℕ):ℝ)/(unit:ℝ) ≤ (112/125)*(1-(base:ℝ)/(unit:ℝ)) := by
  have hn := Nat.div_mul_le_self ((unit-base)*112) 125
  have h : (((unit-base)*112/125:ℕ):ℝ)*125 ≤ ((unit:ℝ)-(base:ℝ))*112 := by
    have hr : ((((unit-base)*112/125)*125:ℕ):ℝ) ≤ (((unit-base)*112:ℕ):ℝ) := by
      exact_mod_cast hn
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb] at hr
    exact hr
  have le := div_le_div_of_nonneg_right
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 125)).mpr h) qpos.le
  refine le.trans_eq ?_
  field_simp [qpos.ne']

private theorem loss_le {mass deviation : ℕ} :
    (mass:ℝ)/(unit:ℝ)*(1+(deviation:ℝ)/(unit:ℝ)) ≤
    (((mass*(unit+deviation)) ⌈/⌉ unit:ℕ):ℝ)/(unit:ℝ) := by
  let loss := (mass*(unit+deviation)) ⌈/⌉ unit
  have hn : mass*(unit+deviation) ≤ loss*unit := by
    rw [mul_comm loss unit]
    exact (ceilDiv_le_iff_le_mul (by norm_num [unit] : 0 < unit)).mp
      (le_refl ((mass*(unit+deviation)) ⌈/⌉ unit))
  have hr : (mass:ℝ)*((unit:ℝ)+(deviation:ℝ)) ≤ (loss:ℝ)*(unit:ℝ) := by exact_mod_cast hn
  calc
    _ = (mass:ℝ)*((unit:ℝ)+(deviation:ℝ))/((unit:ℝ)*(unit:ℝ)) := by
      field_simp [qpos.ne']
    _ ≤ (loss:ℝ)*(unit:ℝ)/((unit:ℝ)*(unit:ℝ)) :=
      div_le_div_of_nonneg_right hr (mul_pos qpos qpos).le
    _ = _ := by dsimp [loss]; field_simp [qpos.ne']

/-- The fixed-point numerator is a safe lower bound for the real A10
expression using the same archived upper enclosures. -/
theorem rounding_sound {base : ℕ} (hb : base ≤ unit) (mass deviation : ℕ → ℕ) :
    ((rowNumerator base mass deviation:ℤ):ℝ)/(unit:ℝ) ≤
      (112/125)*(1-(base:ℝ)/(unit:ℝ)) -
      ∑ k ∈ range 1024, (mass k:ℝ)/(unit:ℝ)*(1+(deviation k:ℝ)/(unit:ℝ)) := by
  have loss : (∑ k ∈ range 1024, (mass k:ℝ)/(unit:ℝ)*(1+(deviation k:ℝ)/(unit:ℝ))) ≤
      (∑ k ∈ range 1024, (((mass k*(unit+deviation k)) ⌈/⌉ unit:ℕ):ℝ))/(unit:ℝ) := by
    simpa only [div_eq_mul_inv, sum_mul] using
      (sum_le_sum (fun k (_:k ∈ range 1024) => loss_le (mass:=mass k) (deviation:=deviation k)))
  simp only [rowNumerator, Int.cast_sub, Int.cast_natCast, sub_div, Int.cast_sum]
  exact sub_le_sub (gain_le hb) loss

/-- Transfer a fixed-point margin to the actual A10 weighted mean.
The archived dominance inequalities remain explicit inputs. -/
theorem model_floor {base : ℕ} (hb : base ≤ unit) (mass deviation : ℕ → ℕ)
    {model actualBase : ℝ} {actualMass actualDeviation : ℕ → ℝ}
    (fixedPoint : 1704298485467 ≤ rowNumerator base mass deviation)
    (baseUpper : actualBase ≤ (base:ℝ)/(unit:ℝ))
    (massBounds : ∀ k < 1024, 0 ≤ actualMass k ∧ actualMass k ≤ (mass k:ℝ)/(unit:ℝ))
    (deviationBounds : ∀ k < 1024,
      0 ≤ actualDeviation k ∧ actualDeviation k ≤ (deviation k:ℝ)/(unit:ℝ))
    (modelBound : (112/125)*(1-actualBase) -
      ∑ k ∈ range 1024, actualMass k*(1+actualDeviation k) ≤ model) :
    0.00605 < model := by
  have first : 0.00605 < 1704298485467/(unit:ℝ) := by norm_num [unit]
  have exactNum : 1704298485467/(unit:ℝ) ≤ ((rowNumerator base mass deviation:ℤ):ℝ)/(unit:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast fixedPoint) qpos.le
  have hGain : (112/125)*(1-(base:ℝ)/(unit:ℝ)) ≤ (112/125)*(1-actualBase) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left baseUpper _) (by norm_num)
  have hCost : (∑ k ∈ range 1024, actualMass k*(1+actualDeviation k)) ≤
      ∑ k ∈ range 1024, (mass k:ℝ)/(unit:ℝ)*(1+(deviation k:ℝ)/(unit:ℝ)) := by
    apply sum_le_sum
    intro k hk
    obtain ⟨_,h₁⟩ := massBounds k (mem_range.mp hk)
    obtain ⟨d₀,d₁⟩ := deviationBounds k (mem_range.mp hk)
    exact mul_le_mul h₁ (add_le_add le_rfl d₁) (by linarith only [d₀])
      (div_nonneg (Nat.cast_nonneg _) qpos.le)
  exact first.trans_le (exactNum.trans ((rounding_sound hb mass deviation).trans
    ((sub_le_sub hGain hCost).trans modelBound)))


/-- The original A10 bin error allowance is valid all the way down to the
actual half-window threshold 2490. The endpoint allowance is included. -/
theorem bin_error_allowance {L i : ℝ} (hL : 2490 ≤ L) (hi : 31/250 ≤ i) :
    (2/5:ℝ)/(L*i)^3 + 2*exp (-(L*i)) ≤ 5/((⌊2500*i⌋₊:ℝ)^3) := by
  have ip : 0 < i := (by norm_num : (0:ℝ)<31/250).trans_le hi
  let t := L*i
  have low : 2490*i ≤ t := mul_le_mul_of_nonneg_right hL ip.le
  have tl : 300 ≤ t := by linarith only [low, hi]
  have tp : 0 < t := by linarith only [tl]
  have e := Real.pow_div_factorial_le_exp t tp.le 4
  norm_num [Nat.factorial_succ] at e
  have ie : exp (-t) ≤ 24/t^4 := by
    rw [exp_neg]
    have h := inv_anti₀ (by positivity : (0:ℝ)<t^4/24) e
    simpa only [inv_div] using h
  have point : (2/5:ℝ)+48/t ≤ 1 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤48) (by norm_num) tl
    norm_num at h
    linarith only [h]
  have cp : 0 < 2500*i := by positivity
  have f1 : 1 ≤ ⌊2500*i⌋₊ := Nat.le_floor (by norm_num; linarith only [hi])
  have fp : (0:ℝ) < (⌊2500*i⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊2500*i⌋₊ by omega)
  have growth : (2500*i)^3 ≤ 5*t^3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) low 3) (by norm_num))
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc
    _ ≤ (2/5:ℝ)/t^3+2*(24/t^4) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ie (by norm_num))
    _ = ((2/5:ℝ)+48/t)/t^3 := by field_simp [tp.ne']; ring
    _ ≤ 1/t^3 := div_le_div_of_nonneg_right point (by positivity)
    _ ≤ 5/(2500*i)^3 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using growth)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ fp.le (Nat.floor_le cp.le) 3)

open LegendreP2 LegendreP2.DusartReduction

/-- The A10 unweighted bin enclosure for actual primes from the high
reciprocal bound derived from the quartic Chebyshev estimate. Both endpoints may be included here.
The left-endpoint estimate has enough slack to use the first natural
floor, avoiding a prime test at the real endpoint. -/
theorem prime_bin {C : ℝ}
    (reciprocal : ∀ x : ℝ, 194 ≤ log x → 2 ≤ x → |D x-C| ≤ tolerance x)
    {L i j : ℝ} (hL : 2490 ≤ L) (hi : 31/250 ≤ i)
    (hij : i ≤ j) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ exp (L*i) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (L*j)) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ (j-i)/i + 5/((⌊2500*i⌋₊:ℝ)^3) := by
  let t := L*i
  let v := L*j
  have Lp : 0 < L := by linarith only [hL]
  have ip : 0 < i := (by norm_num : (0:ℝ) < 31/250).trans_le hi
  have t300 : 300 ≤ t := by
    have h : 2490*i ≤ t := mul_le_mul_of_nonneg_right hL ip.le
    linarith only [h,hi]
  have tp : 0 < t := by linarith only [t300]
  have tv : t ≤ v := mul_le_mul_of_nonneg_left hij Lp.le
  have vp := tp.trans_le tv
  have pa : 2 ≤ exp t := by linarith only [Real.add_one_le_exp t,t300]
  have space := Nat.floor_mono (exp_le_exp.mpr tv)
  let S := (Ioc ⌊exp t⌋₊ ⌊exp v⌋₊).filter Nat.Prime
  have sub : P ⊆ insert ⌊exp t⌋₊ S := by
    intro p h
    obtain ⟨prim, lo, high⟩ := hp p h
    by_cases e : p = ⌊exp t⌋₊
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_ne (Nat.floor_le_of_le lo) (Ne.symm e), Nat.le_floor high⟩, prim⟩)
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)) sub
    (fun _ _ _ => by positivity)
  have outside : ⌊exp t⌋₊ ∉ S := by simp [S]
  rw [sum_insert outside, PrimeMass.bin_eq space] at bound
  have aFloor : exp t/2 ≤ (⌊exp t⌋₊:ℝ) := by
    have near := Nat.lt_floor_add_one (exp t)
    linarith only [pa,near]
  have floorErr : 1/(⌊exp t⌋₊:ℝ) ≤ 2*exp (-t) := by
    have u := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
      (by positivity : 0 < exp t/2) aFloor
    exact u.trans_eq (by rw [exp_neg]; ring)
  have dl : 194 ≤ log (exp t) := by rw [log_exp]; linarith only [t300]
  have dv : 194 ≤ log (exp v) := dl.trans (log_le_log (exp_pos _) (exp_le_exp.mpr tv))
  have lo := (abs_le.mp (reciprocal _ dl pa)).1
  have upTol := (abs_le.mp (reciprocal _ dv (pa.trans (exp_le_exp.mpr tv)))).2
  simp only [D, tolerance, log_exp] at lo upTol
  have ts : (1/5:ℝ)/v^3 ≤ (1/5:ℝ)/t^3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos tp _) (pow_le_pow_left₀ tp.le tv 3)
  have logarithmic := log_le_sub_one_of_pos (div_pos vp tp)
  rw [Real.log_div vp.ne' tp.ne'] at logarithmic
  have arg : v/t - 1 = (j-i)/i := by
    dsimp [v,t]
    field_simp [Lp.ne',ip.ne']
  rw [arg] at logarithmic
  have tol : Cutpoints.cumulative ⌊exp v⌋₊-Cutpoints.cumulative ⌊exp t⌋₊ ≤
      log v-log t+(1/5:ℝ)/v^3+(1/5:ℝ)/t^3 := by
    linarith only [lo,upTol]
  have subtotal :
      (∑ p ∈ P, 1/(p:ℝ)) ≤ (j-i)/i+((2/5:ℝ)/t^3+2*exp (-t)) := calc
    _ ≤ 1/(⌊exp t⌋₊:ℝ)+(log v-log t+(1/5:ℝ)/v^3+(1/5:ℝ)/t^3) :=
      bound.trans (add_le_add le_rfl tol)
    _ ≤ 2*exp (-t)+((j-i)/i+(1/5:ℝ)/t^3+(1/5:ℝ)/t^3) :=
      add_le_add floorErr (add_le_add (add_le_add logarithmic ts) le_rfl)
    _ = _ := by ring
  exact subtotal.trans (add_le_add le_rfl (bin_error_allowance hL hi))


/-- Actual marked-prime mass in a finite A10 bin, with its weight bounded
at the left endpoint and with the exact original reciprocal allowance. -/
theorem marked_prime_bin {C : ℝ}
    (reciprocal : ∀ x : ℝ, 194 ≤ log x → 2 ≤ x → |D x-C| ≤ tolerance x)
    {L i j : ℝ} (hL : 2490 ≤ L) (hi : 31/250 ≤ i)
    (hij : i ≤ j) (hv : j ≤ 125/263) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ exp (L*i) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (L*j)) :
    (∑ p ∈ P, (1-(263/125)*(log (p:ℝ)/L))/(p:ℝ)) ≤
      (1-(263/125)*i)*((j-i)/i + 5/((⌊2500*i⌋₊:ℝ)^3)) := by
  have Lp : 0 < L := by linarith only [hL]
  have coefficient : 0 ≤ 1-(263/125:ℝ)*i := by linarith only [hij,hv]
  have bound := prime_bin reciprocal hL hi hij P hp
  calc
    _ ≤ ∑ p ∈ P, (1-(263/125:ℝ)*i)/(p:ℝ) := by
      apply sum_le_sum
      intro p hp'
      obtain ⟨prim,low,_⟩ := hp p hp'
      have hpreal : 0 < (p:ℝ) := by exact_mod_cast prim.pos
      have lp : i ≤ log (p:ℝ)/L := by
        apply (le_div_iff₀ Lp).mpr
        have logLow := log_le_log (exp_pos _) low
        rwa [log_exp,mul_comm] at logLow
      exact div_le_div_of_nonneg_right (by linarith only [lp]) hpreal.le
    _ = (1-(263/125:ℝ)*i)* (∑ p ∈ P, 1/(p:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left bound coefficient

end OppermannP2.TailEarlyRows
