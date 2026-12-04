module

public import LegendreP2.NestedTauAudit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace LegendreP2.NestedDamping
open Real MeasureTheory Set Filter Topology NestedBJS
noncomputable section

/-- A rational upper solution for the exponential integral on [3,∞). -/
private def P (x : ℝ) := x^5+29*x^4+272*x^3+954*x^2+1044*x+120
private def Q (x : ℝ) := x^6+30*x^5+300*x^4+1200*x^3+1800*x^2+720*x
private def R (x : ℝ) := P x/Q x
private def U (x : ℝ) := exp (-x)*R x
private def major (x : ℝ) := exp (-x)*(1/x+86400/(Q x)^2)

private theorem sup_deriv {x : ℝ} (hp : 0<x) : HasDerivAt U (-(major x)) x := by
  have q : Q x ≠ 0 := by dsimp [Q]; positivity
  have dp := (((((((hasDerivAt_id x).pow 5).add (((hasDerivAt_id x).pow 4).const_mul 29)).add (((hasDerivAt_id x).pow 3).const_mul 272)).add (((hasDerivAt_id x).pow 2).const_mul 954)).add ((hasDerivAt_id x).const_mul 1044)).add (hasDerivAt_const x (120:ℝ)))
  have dq := (((((((hasDerivAt_id x).pow 6).add (((hasDerivAt_id x).pow 5).const_mul 30)).add (((hasDerivAt_id x).pow 4).const_mul 300)).add (((hasDerivAt_id x).pow 3).const_mul 1200)).add (((hasDerivAt_id x).pow 2).const_mul 1800)).add ((hasDerivAt_id x).const_mul 720))
  have de := (((hasDerivAt_id x).neg.exp).mul (dp.div dq q))
  change HasDerivAt (fun t => exp (-t)*(P t/Q t)) _ x
  convert de using 1 <;> try rfl
  dsimp [major,P,Q]
  have qq : 0 < Q x := by unfold Q; positivity
  dsimp [Q] at qq
  field_simp [ne_of_gt qq,hp.ne']
  ring

private theorem bounds {x : ℝ} (h : 3≤x) : 0≤R x ∧ R x≤R 3 := by
  have xp : 0<x := by linarith
  have qp : 0<Q x := by unfold Q; positivity
  constructor
  · unfold R P Q; positivity
  · unfold R
    apply (div_le_iff₀ qp).mpr
    generalize ht : x-3=t at *
    have pos : 0≤t := by linarith
    have eqn : x=t+3 := by linarith
    rw [eqn]; norm_num [P,Q]
    apply sub_nonneg.mp
    ring_nf
    positivity

private theorem sup_limit : Tendsto U atTop (𝓝 0) := by
  apply squeeze_zero' (f:=U) (g:=fun x => exp (-x)*R 3)
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx using mul_nonneg (exp_pos _).le (bounds hx).1
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx using mul_le_mul_of_nonneg_left (bounds hx).2 (exp_pos _).le
  · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (R 3)

private theorem major_pos {x : ℝ} (hx : 0<x) : 0≤major x := by unfold major; positivity

private theorem exponential_integral_upper {a : ℝ} (ha : 3≤a) : (∫ x in Ioi a, exp (-x)/x) ≤ exp (-a)*R a := by
  have der (x : ℝ) (hx : x∈Ici a) := sup_deriv (by linarith [hx.out] : 0<x)
  have sign (x : ℝ) (hx : x∈Ioi a) : -(major x)≤0 := neg_nonpos.mpr (major_pos (by linarith [hx.out]))
  have cont : ContinuousWithinAt U (Ici a) a := (der a self_mem_Ici).continuousAt.continuousWithinAt
  have m := integrableOn_Ioi_deriv_of_nonpos cont (fun x hx => der x (mem_Ici.mpr hx.out.le)) sign sup_limit
  have v := integral_Ioi_of_hasDerivAt_of_nonpos cont (fun x hx => der x (mem_Ici.mpr hx.out.le)) sign sup_limit
  have positive : IntegrableOn major (Ioi a) := by simpa using m.neg
  have up (x : ℝ) (hx : x∈Ioi a) : exp (-x)/x ≤ major x := by
    dsimp [major]; rw [div_eq_mul_inv,one_div]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le
  have integrable : IntegrableOn (fun x : ℝ => exp (-x)/x) (Ioi a) := by
    apply positive.mono' ((Real.measurable_exp.comp measurable_id.neg).div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi a))] with x hx
    change ‖exp (-x)/x‖ ≤ major x
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (exp_pos _).le (by linarith [hx.out]))]
    exact up x hx
  have cmp := setIntegral_mono_on integrable positive measurableSet_Ioi up
  rw [integral_neg,zero_sub,neg_inj] at v
  exact cmp.trans_eq v

/-- Equation (24), after the change of variable x=t−1. -/
def H (s : ℝ) := ∫ x in Ioi (s-1), h7 x

theorem H_eq (s : ℝ) : H s = ∫ x in Ioi s,h7 (x-1) := by
  have shift := (measurePreserving_sub_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (measurableEmbedding_subRight (1:ℝ)) h7 (Ioi (s-1))
  have dom : (fun x : ℝ => x-1) ⁻¹' Ioi (s-1)=Ioi s := by ext x; simp
  rw [dom] at shift
  exact shift.symm

theorem h_integrable (a : ℝ) : IntegrableOn h7 (Ioi a) := by
  have meas : Measurable h7 := by
    unfold h7
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (Real.measurable_exp.comp measurable_id.neg)
        ((measurable_const.div measurable_id).mul (Real.measurable_exp.comp measurable_id.neg)))
  apply (integrableOn_exp_neg_Ioi a).mono' meas.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  unfold h7
  split_ifs with h₂ h₃
  · rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_neg h₂)
  · rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  · have xp : 0<x := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_left (exp_pos _).le ((div_le_one xp).mpr (le_of_not_ge h₃))

theorem shifted_integrable (s : ℝ) : IntegrableOn (fun t => h7 (t-1)) (Ioi s) := by
  have mp := (measurePreserving_sub_right (volume : Measure ℝ) 1).restrict_preimage_emb
    (measurableEmbedding_subRight (1:ℝ)) (Ioi (s-1))
  have dom : (fun x : ℝ => x-1) ⁻¹' Ioi (s-1)=Ioi s := by ext x; simp
  have h := mp.integrable_comp_of_integrable (h_integrable (s-1))
  rwa [dom] at h

private theorem high {a : ℝ} (ha : 3≤a) : (∫ x in Ioi a, h7 x)≤3*exp (-a)*R a := by
  have eqn : (∫ x in Ioi a, h7 x)=∫ x in Ioi a, 3*(exp (-x)/x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xt := ha.trans_lt hx.out
    simp only [h7,if_neg (by linarith : ¬x≤2),if_neg xt.not_ge]; ring
  rw [eqn,integral_const_mul]
  linarith only [exponential_integral_upper ha]

private def A : ℝ := (3*R 3-1)*exp (-3)

private theorem middle {a : ℝ} (hl : 2≤a) (hu : a≤3) : (∫ x in Ioi a, h7 x) ≤ exp (-a)+A := by
  have int := intervalIntegral.integral_interval_add_Ioi (h_integrable a) (h_integrable 3)
  have agree : (∫ x in a..3,h7 x)=∫ x in a..3,exp (-x) := by
    rw [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hu]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [h7,(hl.trans_lt hx.1).not_ge,hx.2]
  have ordinary := intervalIntegral.integral_interval_add_Ioi (integrableOn_exp_neg_Ioi a) (integrableOn_exp_neg_Ioi 3)
  rw [integral_exp_neg_Ioi,integral_exp_neg_Ioi] at ordinary
  unfold A
  linarith only [int,agree,ordinary,high (a:=3) le_rfl]

private theorem low {a : ℝ} (hu : a≤2) : (∫ x in Ioi a,h7 x) ≤ (3-a)*exp (-2)+A := by
  have int := intervalIntegral.integral_interval_add_Ioi (h_integrable a) (h_integrable 2)
  have agree : (∫ x in a..2,h7 x)=∫ _x in a..2,exp (-2) := by
    rw [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hu]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx; simp [h7,hx.2]
  rw [intervalIntegral.integral_const,smul_eq_mul] at agree
  linarith only [int,agree,middle (a:=2) le_rfl (by norm_num)]

private theorem scaled_A : A ≤ -(0.07862:ℝ)*exp (-2) := by
  have e : exp (-2)=exp 1*exp (-3) := by rw [←exp_add]; norm_num
  rw [A,e]
  calc
    _ ≤ (-(0.07862:ℝ)*exp 1)*exp (-3) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      norm_num [R,P,Q]
      linarith only [Real.exp_one_lt_d9]
    _ = _ := by ring

private def ratio (s : ℝ) := exp (s-2)*(3.92138-s)/s
private theorem ratio_decreases : AntitoneOn ratio (Ici 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2)
    (f':= fun s => exp (s-2)*(-(s-2)^2-0.07862*(s-1))/s^2)
  · unfold ratio
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    intro x hx; exact ne_of_gt (by linarith [hx.out] : 0<x)
  · intro s hs
    rw [interior_Ici] at hs
    have sp : 0<s := by linarith [hs.out]
    have hd := ((((hasDerivAt_id s).sub_const 2).exp.mul ((hasDerivAt_const s (3.92138:ℝ)).sub (hasDerivAt_id s))).div (hasDerivAt_id s) sp.ne')
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1 <;> try rfl
    dsimp; ring
  · intro s hs
    rw [interior_Ici] at hs
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    nlinarith only [sq_nonneg (s-2),hs.out]

def base (i : Fin 6) : ℝ := 2+(i.val:ℝ)/5

private theorem ratio_base (i : Fin 6) : ratio (base i) ≤ (NestedTau.kappa i:ℝ) := by
  have unit : exp (1/5:ℝ)≤1.221403 := by
    by_contra! bad
    have p := pow_lt_pow_left₀ bad (by norm_num) (by decide : 5≠0)
    rw [←Real.exp_nat_mul] at p
    norm_num at p
    linarith only [p,Real.exp_one_lt_d9]
  have scaled : exp (base i-2)≤(1.221403:ℝ)^i.val := by
    rw [base,show 2+(i.val:ℝ)/5-2=i.val*(1/5:ℝ) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le unit _
  have sign : 0≤3.92138-base i := by fin_cases i <;> norm_num [base]
  have P := mul_le_mul_of_nonneg_right scaled sign
  apply (div_le_iff₀ (by unfold base; positivity : 0<base i)).mpr
  exact P.trans (by fin_cases i <;> norm_num [base,NestedTau.kappa])

private theorem h_mid {s : ℝ} (hs : 2≤s) (h3 : s≤3) : h7 s = exp (-s) := by
  unfold h7; split_ifs with h
  · obtain rfl : s=2 := by linarith
    rfl
  · rfl

private theorem h_high {s : ℝ} (h : 3≤s) : s*h7 s=3*exp (-s) := by
  have sp : 0<s := by linarith
  unfold h7
  rw [if_neg (by linarith : ¬s≤2)]
  split_ifs with eqn
  · obtain rfl : s=3 := by linarith
    rfl
  · field_simp

private theorem high_kappa {s : ℝ} (h : 3≤s) : H s ≤ 0.8349*(s*h7 s) := by
  have e : exp (-(s-1))=exp 1*exp (-s) := by rw [←exp_add]; congr 1; ring
  rw [h_high h]
  by_cases four : s≤4
  · have up := middle (a:=s-1) (by linarith) (by linarith)
    rw [e] at up
    have a : 0≤exp 1-3*0.8349 := by linarith only [Real.exp_one_gt_d9]
    have b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) a
    have coeff : (exp 1-3*0.8349)+(3*R 3-1)≤0 := by
      norm_num [R,P,Q]; linarith only [Real.exp_one_lt_d9]
    have cc := mul_nonpos_of_nonpos_of_nonneg coeff (exp_pos (-3)).le
    unfold H; dsimp [A] at up; linarith only [up,b,cc]
  · have h3 : 3≤s-1 := by linarith
    have up := high h3
    rw [e] at up
    have cap : exp 1*R 3≤0.8349 := by norm_num [R,P,Q]; linarith only [Real.exp_one_lt_d9]
    have cp := (mul_le_mul_of_nonneg_left (bounds h3).2 (exp_pos _).le).trans cap
    have hh := mul_le_mul_of_nonneg_right cp (exp_pos (-s)).le
    unfold H; linarith only [up,hh]

/-- The six bounds (25) for all larger real arguments. -/
theorem lemma10 (i : Fin 6) {s : ℝ} (hs : base i≤s) : H s ≤ (NestedTau.kappa i:ℝ)*s*h7 s := by
  have start : 2≤base i := by unfold base; exact le_add_of_nonneg_right (by positivity)
  have s2 := start.trans hs
  have sp : 0<s := by linarith
  by_cases three : 3≤s
  · have kk : (0.8349:ℝ)≤(NestedTau.kappa i:ℝ) := by fin_cases i <;> norm_num [NestedTau.kappa]
    have val := high_kappa three
    rw [mul_assoc]
    exact val.trans (mul_le_mul_of_nonneg_right kk (by rw [h_high three]; positivity))
  · have raw := low (a:=s-1) (by linarith)
    have diff : H s ≤ (3.92138-s)*exp (-2) := by unfold H; linarith only [raw,scaled_A]
    have c := (ratio_decreases (mem_Ici.mpr start) (mem_Ici.mpr s2) hs).trans (ratio_base i)
    have cap := (div_le_iff₀ sp).mp c
    have compare := mul_le_mul_of_nonneg_right cap (exp_pos (-s)).le
    have id : exp (s-2)*exp (-s)=exp (-2) := by rw [←exp_add]; congr 1; ring
    rw [h_mid s2 (le_of_not_ge three)]
    linarith only [diff,compare,congrArg (fun x : ℝ => (3.92138-s)*x) id]

/-- The low-argument bound (26) for the odd-layer boundary term. -/
theorem lemma10_small {s : ℝ} (h1 : 1≤s) (h3 : s≤3) : H 3≤0.9214*s*h7 s := by
  have u := middle (a:=2) le_rfl (by norm_num)
  have start : H 3≤0.9214*exp (-2) := by
    unfold H; norm_num; linarith only [u,scaled_A,exp_pos (-2)]
  have v := NestedTau.gamma_low_boundary h1 h3
  have sp : 0<s := by linarith
  have w : exp (-2)≤s*h7 s := by
    rw [show h7 2=exp (-2) by norm_num [h7]] at v
    have scaled := mul_le_mul_of_nonneg_left v sp.le
    field_simp [sp.ne'] at scaled
    linarith only [scaled]
  linarith only [start,w]

end
end LegendreP2.NestedDamping
