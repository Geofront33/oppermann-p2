module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace LegendreP2.TentFourier
open Set Real MeasureTheory intervalIntegral
noncomputable section

/-- Rescaled majorant for the two frequency formulas. Powers are normalized
to agree at the crossover point K. -/
def envelope (K a b x : ℝ) := if x≤K then (x/K)^a else (x/K)^b

private theorem env_nonneg {K : ℝ} (hk : 0<K) (a b : ℝ) {x : ℝ} (hx : 0≤x) :
    0≤envelope K a b x := by
  unfold envelope;split <;> exact rpow_nonneg (div_nonneg hx hk.le) _

private theorem env_anti {K a b : ℝ} (hk : 0<K) (ha : a≤0) (hb : b≤0) :
    AntitoneOn (envelope K a b) (Ioi 0) := by
  intro x hx y hy xy
  have xk:=div_pos hx hk
  have yk:=div_pos hy hk
  have le:=div_le_div_of_nonneg_right xy hk.le
  unfold envelope
  split_ifs with h₁ h₂ h₃
  · exact rpow_le_rpow_of_nonpos xk le ha
  · exact False.elim (h₂ (xy.trans h₁))
  · exact (rpow_le_one_of_one_le_of_nonpos ((one_le_div hk).mpr (le_of_not_ge h₁)) hb).trans
      (one_le_rpow_of_pos_of_le_one_of_nonpos xk ((div_le_one hk).mpr h₃) ha)
  · exact rpow_le_rpow_of_nonpos xk le hb

/-- The integral test with a possible integrable singularity at zero.
Clamping its first unit cell preserves all positive integer samples. -/
private theorem compare_pos {f : ℝ→ℝ} (anti : AntitoneOn f (Ioi 0))
    (pos : ∀x∈Ioi 0,0≤f x) (integrable : IntegrableOn f (Ioi 0)) :
    Summable (fun k : ℕ=>f (k+1:ℕ)) ∧ (∑'k:ℕ,f (k+1:ℕ))≤∫x in Ioi 0,f x := by
  let g:=fun x : ℝ=>f (max 1 x)
  have ag : AntitoneOn g (Ici 0) := by
    intro x _ y _ xy
    exact anti (show 0<max 1 x from zero_lt_one.trans_le (le_max_left ..))
      (show 0<max 1 y from zero_lt_one.trans_le (le_max_left ..)) (max_le_max_left 1 xy)
  have nn (x : ℝ) (_ : x∈Ioi 0) : 0≤g x := pos _ (show 0<max 1 x from zero_lt_one.trans_le (le_max_left ..))
  have dom (x : ℝ) (h : x∈Ioi 0) : g x≤f x :=
    anti h (show 0<max 1 x from zero_lt_one.trans_le (le_max_left ..)) (le_max_right ..)
  have ig : IntegrableOn g (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
    apply IntegrableOn.union
    · apply (integrableOn_congr_fun (g:=fun _ : ℝ=>f 1) _ measurableSet_Ioc).mpr
      · exact integrableOn_const (hs:=measure_Ioc_lt_top.ne)
      · intro x hx; exact congrArg f (max_eq_left hx.2)
    · apply (integrableOn_congr_fun (g:=f) _ measurableSet_Ioi).mpr
      · exact integrable.mono_set (Ioi_subset_Ioi zero_le_one)
      · intro x hx;exact congrArg f (max_eq_right hx.le)
  have eq (k : ℕ) : g (k+1:ℕ)=f (k+1:ℕ) := by
    dsimp [g];rw [max_eq_right (by exact_mod_cast Nat.le_add_left 1 k)]
  have sum:=ag.tsum_add_one_le_integral ig nn
  have summ:= (summable_nat_add_iff 1).mpr (ag.summable_of_integrableOn_Ioi_zero ig nn)
  simp_rw [eq] at sum summ
  exact ⟨summ,sum.trans (setIntegral_mono_on ig integrable measurableSet_Ioi dom)⟩

/-- The exact improper integral, valid for any crossover and all real
powers used in the Fourier estimates. -/
theorem envelope_integral {K a b : ℝ} (hk : 0<K) (ha : -1<a) (hb : b< -1) :
    IntegrableOn (envelope K a b) (Ioi 0) ∧
      (∫x in Ioi 0,envelope K a b x)=K*(1/(a+1)-1/(b+1)) := by
  have sm : EqOn (envelope K a b) (fun x:ℝ=>x^a/(K^a)) (Ioc 0 K) := by
    intro x hx
    rw [envelope,if_pos hx.2,div_rpow hx.1.le hk.le]
  have lg : EqOn (envelope K a b) (fun x:ℝ=>x^b/(K^b)) (Ioi K) := by
    intro x hx
    rw [envelope,if_neg (not_le.mpr hx),div_rpow (hk.trans hx).le hk.le]
  have ia : IntegrableOn (fun x:ℝ=>x^a/(K^a)) (Ioc 0 K) :=
    ((intervalIntegrable_rpow' (a:=0) (b:=K) ha).1).div_const _
  have ib : IntegrableOn (fun x:ℝ=>x^b/(K^b)) (Ioi K) :=
    (integrableOn_Ioi_rpow_of_lt hb hk).div_const _
  have sa := (integrableOn_congr_fun sm measurableSet_Ioc).mpr ia
  have sb := (integrableOn_congr_fun lg measurableSet_Ioi).mpr ib
  rw [←Ioc_union_Ioi_eq_Ioi hk.le]
  refine ⟨sa.union sb,?_⟩
  rw [setIntegral_union (disjoint_left.mpr (fun x hx hy=> hx.2.not_gt hy)) measurableSet_Ioi sa sb,
    setIntegral_congr_fun measurableSet_Ioc sm,setIntegral_congr_fun measurableSet_Ioi lg,
    ←intervalIntegral.integral_of_le hk.le,intervalIntegral.integral_div,
    integral_rpow (Or.inl ha),MeasureTheory.integral_div,integral_Ioi_rpow_of_lt hb hk,
    Real.zero_rpow (by linarith : a+1≠0),sub_zero,
    Real.rpow_add_one hk.ne',Real.rpow_add_one hk.ne']
  field_simp [(Real.rpow_pos_of_pos hk a).ne',(Real.rpow_pos_of_pos hk b).ne'];ring

theorem envelope_sum {K a b : ℝ} (hk : 0<K) (ha : -1<a) (ha' : a≤0) (hb : b< -1) :
    Summable (fun k : ℕ=>envelope K a b (k+1:ℕ)) ∧
    (∑'k:ℕ,envelope K a b (k+1:ℕ))≤K*(1/(a+1)-1/(b+1)) := by
  have e:=envelope_integral hk ha hb
  have h:=compare_pos (env_anti hk ha' (by linarith : b≤0)) (fun _ hx=>env_nonneg hk _ _ hx.le) e.1
  exact ⟨h.1,h.2.trans_eq e.2⟩

/-- Both frequency signs, at positive index k. The rectangle aspect parameter
is the product of its two left endpoints divided by the triangle radius. -/
def omega (t x : ℝ) := 2/t*min 1 (((2/π)*t/x)^2)
def moment (t e : ℝ) := ∑'k:ℕ,omega t (k+1:ℕ)*(((k+1:ℕ):ℝ)/t)^e

theorem moment_bound {t e : ℝ} (ht : 0<t) (lo : -1<e) (hi : e<1) :
    Summable (fun k:ℕ=>omega t (k+1:ℕ)*(((k+1:ℕ):ℝ)/t)^e) ∧
      moment t e≤2*(2/π)^(e+1)*(1/(min 0 e+1)-1/(e-1)) := by
  let c := (2:ℝ)/π
  let K := c*t
  let a := min 0 e
  let b := e-2
  have cp : 0<c := by dsimp [c];positivity
  have kp : 0<K := mul_pos cp ht
  have pos : 0≤2/t*c^e := by positivity
  have env:=envelope_sum (K:=K) (a:=a) (b:=b) kp (lt_min (by norm_num) lo)
    (min_le_left ..) (by dsimp [b];linarith)
  have cell {x : ℝ} (xp : 0<x) : omega t x*(x/t)^e≤(2/t*c^e)*envelope K a b x := by
    have s0 := div_pos xp kp
    have s : x/t=c*(x/K) := by dsimp [K];field_simp
    rw [s,Real.mul_rpow cp.le s0.le]
    change 2/t*min 1 ((K/x)^2)*(c^e*(x/K)^e)≤_
    by_cases s1 : x≤K
    · have m:=min_le_left 1 ((K/x)^2)
      have le:=rpow_le_rpow_of_exponent_ge s0 ((div_le_one kp).mpr s1) (min_le_right 0 e)
      rw [envelope,if_pos s1]
      calc
        _ ≤ (2/t*1)*(c^e*(x/K)^e) := by gcongr
        _ = (2/t*c^e)*(x/K)^e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left le pos
    · have m:=min_le_right 1 ((K/x)^2)
      have inv : K/x=(x/K)⁻¹ := by field_simp
      rw [envelope,if_neg s1,show b=e-2 from rfl,rpow_sub s0,rpow_two]
      calc
        _ ≤ (2/t*(K/x)^2)*(c^e*(x/K)^e) := by gcongr
        _ = _ := by rw [inv];ring
  have bounds (k : ℕ) := cell (x:=((k+1:ℕ):ℝ)) (by positivity)
  have summable := env.1.mul_left (2/t*c^e)
  have h := summable.of_nonneg_of_le (fun k=>show 0≤omega t (k+1:ℕ)*(((k+1:ℕ):ℝ)/t)^e by unfold omega;positivity) bounds
  refine ⟨h,?_⟩
  have top := mul_le_mul_of_nonneg_left env.2 pos
  rw [←tsum_mul_left] at top
  apply (h.tsum_le_tsum bounds summable).trans (top.trans_eq ?_)
  dsimp only [K,b,a]
  rw [show e-2+1=e-1 by ring,Real.rpow_add_one cp.ne']
  field_simp

/-- Constants for the joint square root over frequencies in the truncated
difference estimate. They hold uniformly, including below the first mode. -/
theorem half_moments {t : ℝ} (ht : 0<t) :
    moment t 0≤2.55 ∧ moment t (1/2)≤3.05 ∧ moment t (-1/2)≤4.256 := by
  let c:=(2:ℝ)/π
  have cp : 0<c := by dsimp [c];positivity
  have cap : c≤2/3.1415 := by dsimp [c];gcongr;exact Real.pi_gt_d4.le
  have sq:=Real.sq_sqrt cp.le
  have root : Real.sqrt c≤0.79791 := by nlinarith [Real.sqrt_nonneg c]
  have z:=(moment_bound (e:=0) ht (by norm_num) (by norm_num)).2
  have p:=(moment_bound (e:=1/2) ht (by norm_num) (by norm_num)).2
  have m:=(moment_bound (e:= -1/2) ht (by norm_num) (by norm_num)).2
  change _≤2*c^((0:ℝ)+1)*_ at z
  change _≤2*c^((1/2:ℝ)+1)*_ at p
  change _≤2*c^((-1/2:ℝ)+1)*_ at m
  rw [Real.rpow_add_one cp.ne',←Real.sqrt_eq_rpow] at p
  rw [show (-1/2:ℝ)+1=1/2 by norm_num,←Real.sqrt_eq_rpow] at m
  norm_num at z p m
  refine ⟨by linarith only [z,cap],?_,by linarith only [m,root]⟩
  have prod:=mul_le_mul root cap cp.le (by norm_num)
  nlinarith only [p,prod]

end
end LegendreP2.TentFourier
