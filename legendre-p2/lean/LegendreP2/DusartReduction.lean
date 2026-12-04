module

public import LegendreP2.Cutpoints
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace LegendreP2.DusartReduction
open Finset Real MeasureTheory
noncomputable section

def D (x : ℝ) := Cutpoints.cumulative ⌊x⌋₊ - log (log x)
def E (x : ℝ) := Chebyshev.theta x-x
def g (t : ℝ) := (t*log t)⁻¹
def kernel (t : ℝ) := (1+log t)/(t^2*log t^2)
def primitive (t : ℝ) := log (log t)-(log t)⁻¹
def moment (p : ℕ) : ℝ := if p.Prime then log p else 0

private theorem dg {t : ℝ} (ht : 1<t) : HasDerivAt g (-kernel t) t := by
  have tz : t ≠ 0 := by linarith
  have lp := Real.log_pos ht
  apply (((hasDerivAt_id t).mul (Real.hasDerivAt_log tz)).inv (mul_ne_zero tz lp.ne')).congr_deriv
  change -(1 * log t + t * t⁻¹) / (t * log t)^2 = -kernel t
  unfold kernel
  field_simp [tz,lp.ne']; ring

private theorem dp {t : ℝ} (ht : 1<t) : HasDerivAt primitive (kernel t*t) t := by
  have tz : t≠0 := by linarith
  have l := Real.hasDerivAt_log tz
  have lp := Real.log_pos ht
  apply ((l.log lp.ne').sub (l.inv lp.ne')).congr_deriv
  unfold kernel
  field_simp [tz,lp.ne']; ring

private theorem ker_cont {a b : ℝ} (ha : 1<a) (hb : a≤b) : ContinuousOn kernel (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hb]; intro t ht
  have ht' := ha.trans_le ht.1
  have tz : t≠0 := by linarith
  have lz := (Real.log_pos ht').ne'
  unfold kernel
  fun_prop (disch := positivity)

private theorem theta_moment (t : ℝ) : (∑ p ∈ Icc 0 ⌊t⌋₊,moment p)=Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
  rfl

private theorem term_eq (p : ℕ) : Cutpoints.term p = g p * moment p := by
  by_cases pr : p.Prime
  · have tp : (1:ℝ)<p := by exact_mod_cast pr.one_lt
    have pp : (p:ℝ)≠0 := by linarith
    have lz := (Real.log_pos tp).ne'
    simp [Cutpoints.term,moment,g,pr,field]
  · simp [Cutpoints.term,moment,pr]

/-- Finite-endpoint form of the partial-summation identity used in the proof
of Dusart's Theorem 5.6, with the true Chebyshev function. -/
theorem difference {a b : ℝ} (ha : 1<a) (hb : a≤b) :
    D b-D a = g b*E b - g a*E a + ∫ t in a..b, kernel t*E t := by
  have co := ker_cont ha hb
  have gdiff (t : ℝ) (h : t∈Set.Icc a b) := (dg (ha.trans_le h.1)).differentiableAt
  have gd : IntegrableOn (deriv g) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    refine (co.neg.mono (by rw [Set.uIcc_of_le hb])).congr ?_
    intro t ht; exact (dg (ha.trans_le ht.1)).deriv
  have abel := sum_mul_eq_sub_sub_integral_mul moment (by linarith : 0≤a) hb gdiff gd
  simp only [theta_moment] at abel
  rw [←intervalIntegral.integral_of_le hb] at abel
  have derivInt : (∫ t in a..b,deriv g t*Chebyshev.theta t) =
      -(∫ t in a..b,kernel t*Chebyshev.theta t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le hb] at ht
    change deriv g t * _ = -(_ * _)
    rw [(dg (ha.trans_le ht.1)).deriv,neg_mul]
  rw [derivInt,sub_neg_eq_add] at abel
  have acc : Cutpoints.cumulative ⌊b⌋₊-Cutpoints.cumulative ⌊a⌋₊ =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,g p*moment p := by
    simp only [←term_eq,Cutpoints.cumulative,Nat.range_succ_eq_Icc_zero]
    have sub : Icc 0 ⌊a⌋₊ ⊆ Icc 0 ⌊b⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hb)
    rw [←sum_sdiff_eq_sub sub]
    congr 1; ext p; simp only [mem_sdiff,mem_Icc,mem_Ioc,Nat.zero_le,true_and,not_le]; tauto
  have base := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive)
    (f':=fun t => kernel t*t) (a:=a) (b:=b)
    (fun t ht => dp (ha.trans_le ((Set.uIcc_of_le hb) ▸ ht : t∈Set.Icc a b).1))
    ((co.mul continuous_id.continuousOn).intervalIntegrable)
  have thi : IntervalIntegrable (fun t => kernel t*Chebyshev.theta t) volume a b :=
    Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul co
  have ii : (∫ t in a..b,kernel t*E t) =
      (∫ t in a..b,kernel t*Chebyshev.theta t) - ∫ t in a..b,kernel t*t := by
    simp only [E,mul_sub]
    exact intervalIntegral.integral_sub thi ((co.mul continuous_id.continuousOn).intervalIntegrable)
  have prod (x : ℝ) (hx : 1<x) : g x*x=(log x)⁻¹ := by dsimp [g]; field_simp [show x≠0 by linarith]
  rw [ii,base]
  simp only [D,E,mul_sub,prod _ ha,prod _ (ha.trans_le hb),primitive]
  linarith only [abel,acc]

private def centered (x : ℝ) := D x-g x*E x
private def radius (x : ℝ) := 1/(6*log x^3) + 1/(8*log x^4)
private def majorant (x : ℝ) := (1+log x)/(2*x*log x^5)

private theorem dr {t : ℝ} (ht : 1<t) : HasDerivAt (fun x => -radius x) (majorant t) t := by
  have tz : t≠0 := by linarith
  have l := Real.hasDerivAt_log tz
  have lz := (Real.log_pos ht).ne'
  have h₃ := ((l.pow 3).const_mul 6).inv (by positivity : (6:ℝ)*log t^3 ≠ 0)
  have h₄ := ((l.pow 4).const_mul 8).inv (by positivity : (8:ℝ)*log t^4 ≠ 0)
  simp only [radius,one_div]
  apply (h₃.add h₄).neg.congr_deriv
  unfold majorant
  simp only [Pi.pow_apply]
  field_simp [tz,lz]; ring

/-- Explicit Chebyshev estimate in Dusart's Table 1 at the high cutoff. -/
def ThetaBound : Prop := ∀ x : ℝ, 767135587 ≤ x → |E x| ≤ x/(2*log x^3)

private theorem centered_bound (h : ThetaBound) {a b : ℝ} (ha : 767135587≤a) (hb : a≤b) :
    |centered b-centered a| ≤ radius a-radius b := by
  have ha' : 1<a := by linarith
  have core := difference ha' hb
  have id : centered b-centered a = ∫ t in a..b,kernel t*E t := by dsimp [centered]; linarith only [core]
  have co := ker_cont ha' hb
  have th : IntervalIntegrable (fun t => kernel t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul co
  have mc : ContinuousOn majorant (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hb]; intro t ht
    have tw := ha'.trans_le ht.1
    have tz : 0<t := by linarith
    have lz := log_pos tw
    unfold majorant
    fun_prop (disch := positivity)
  have im := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => -radius t)
    (f':=majorant) (a:=a) (b:=b)
    (fun t ht => dr (ha'.trans_le ((Set.uIcc_of_le hb) ▸ ht : t∈Set.Icc a b).1)) mc.intervalIntegrable
  rw [id]
  calc
    _ ≤ ∫ t in a..b, |kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hb
    _ ≤ ∫ t in a..b, majorant t := by
      apply intervalIntegral.integral_mono_on hb th.abs mc.intervalIntegrable
      intro t ht
      have tw := ha'.trans_le ht.1
      have tp : 0<t := by linarith
      have lp := log_pos tw
      have kp : 0≤kernel t := by unfold kernel; positivity
      rw [abs_mul,abs_of_nonneg kp]
      apply (mul_le_mul_of_nonneg_left (h t (ha.trans ht.1)) kp).trans_eq
      unfold kernel majorant
      field_simp
    _ = _ := by linarith only [im]

/-- The same constant works at every high endpoint. The proof constructs it
from nested, closed intervals around the corrected reciprocal-prime sum. -/
theorem high_from_theta (h : ThetaBound) : ∃ C : ℝ, ∀ x : ℝ, 767135587 ≤ x →
    |D x - C| ≤ (1/5:ℝ)/(log x)^3 := by
  let S : Set ℝ := {u | ∃ t : ℝ, 767135587≤t ∧ u=centered t-radius t}
  have nz : S.Nonempty := ⟨_,767135587,le_rfl,rfl⟩
  have rad (t : ℝ) (ht : 767135587≤t) : 0≤radius t := by
    have lp := log_pos (by linarith : 1<t)
    dsimp [radius]; positivity
  have cross (t x : ℝ) (ht : 767135587≤t) (hx : 767135587≤x) :
      centered t-radius t ≤ centered x+radius x := by
    rcases le_total t x with hle | hle
    · have d := (abs_le.mp (centered_bound h ht hle)).1
      linarith only [d,rad x hx]
    · have d := (abs_le.mp (centered_bound h hx hle)).2
      linarith only [d,rad t ht]
  have bound (x : ℝ) (hx : 767135587≤x) : ∀ u∈S,u≤centered x+radius x := by
    rintro _ ⟨t,ht,rfl⟩; exact cross t x ht hx
  refine ⟨sSup S,?_⟩
  intro x hx
  have low := le_csSup (show BddAbove S from ⟨_,bound _ hx⟩) (show centered x-radius x∈S from ⟨x,hx,rfl⟩)
  have up := csSup_le nz (bound _ hx)
  have delta : |centered x-sSup S|≤radius x := abs_le.mpr ⟨by linarith,by linarith⟩
  have xp : 0<x := by linarith
  have lp := log_pos (by linarith : 1<x)
  have lg : 19≤log x := by
    apply (le_log_iff_exp_le xp).mpr
    calc
      exp 19 = exp 1^19 := by rw [←Real.exp_nat_mul]; norm_num
      _ ≤ (2.7182818286:ℝ)^19 := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le _
      _ ≤ 767135587 := by norm_num
      _ ≤ x := hx
  have gain : |g x*E x|≤1/(2*log x^4) := by
    have gp : 0≤g x := by dsimp [g]; positivity
    rw [abs_mul,abs_of_nonneg gp]
    apply (mul_le_mul_of_nonneg_left (h x hx) gp).trans_eq
    dsimp [g]; field_simp
  calc
    _ = |(centered x-sSup S)+g x*E x| := by unfold centered; ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ radius x+1/(2*log x^4) := add_le_add delta gain
    _ ≤ _ := by
      unfold radius
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr lg) (pow_nonneg lp.le 3)]

def tolerance (x : ℝ) := (1/5:ℝ)/(log x)^3

open Filter Topology

/-- The reciprocal-prime-sum characterization of the Meissel–Mertens constant. -/
def mertens : ℝ := atTop.limUnder D

theorem tendsto_of_high {C : ℝ} (h : ∀ x : ℝ, 767135587≤x → |D x-C|≤tolerance x) :
    Tendsto D atTop (𝓝 C) := by
  have power := (tendsto_pow_atTop (α:=ℝ) (n:=3) (by decide)).comp Real.tendsto_log_atTop
  have shrinking : Tendsto tolerance atTop (𝓝 0) := power.const_div_atTop (1/5:ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ shrinking
  filter_upwards [eventually_ge_atTop (767135587:ℝ)] with x hx
  simpa only [Real.dist_eq] using h x hx

/-- The high Chebyshev bound selects the canonical constant and bounds the
error at every high endpoint, including the first one. -/
theorem canonical_high (hθ : ThetaBound) : Tendsto D atTop (𝓝 mertens) ∧
    ∀ x : ℝ, 767135587≤x → |D x-mertens|≤tolerance x := by
  obtain ⟨C,hC⟩ := high_from_theta hθ
  have t := tendsto_of_high hC
  have ident : mertens=C := t.limUnder_eq
  rw [ident]
  exact ⟨t,hC⟩

/-- Precisely the remaining real, closed range of the numerical check in
Dusart's proof of Theorem 5.6, using the same constant as the high bound. -/
def finiteRange : Prop := ∀ x∈Set.Icc (2278383:ℝ) 767135587,
  |D x-mertens| ≤ tolerance x

/-- Dusart's original finite range together with the high Chebyshev bound. -/
theorem of_theta_and_finite_range (hθ : ThetaBound) (hfinite : finiteRange) :
    Cutpoints.Dusart56 mertens := by
  intro x hx
  rcases le_total x 767135587 with h|h
  · exact hfinite x ⟨hx,h⟩
  · exact (canonical_high hθ).2 x h

theorem finiteRange_iff_of_theta (hθ : ThetaBound) : finiteRange ↔ Cutpoints.Dusart56 mertens :=
  ⟨of_theta_and_finite_range hθ, fun h x hx => h x hx.1⟩

/-- Optional, stronger sufficient inequalities at integer endpoints. Their
anchor carries an explicit two-sided uncertainty; its lower cutoff alone
does not guarantee that the inequalities can hold. -/
def finiteChecks (anchor : ℕ) : Prop := ∀ k : ℕ, 2278383≤k → k<767135587 →
    let s := Cutpoints.cumulative k
    D anchor + tolerance anchor - tolerance (k+1) ≤ s - log (log (k+1)) ∧
    s - log (log k) ≤ D anchor - tolerance anchor + tolerance (k+1)

private theorem tolerance_antitone {a b : ℝ} (ha : 1<a) (hb : a≤b) :
    tolerance b ≤ tolerance a := by
  unfold tolerance
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos (log_pos ha) _)
  exact pow_le_pow_left₀ (log_pos ha).le (log_le_log (by linarith) hb) _

/-- A separately certified common anchor also suffices for the real-endpoint
bound consumed by both volumes. -/
theorem of_theta_and_finite {anchor : ℕ} (ha : 767135587≤anchor)
    (hθ : ThetaBound) (hf : finiteChecks anchor) : ∃ C, Cutpoints.Dusart56 C := by
  obtain ⟨C,high⟩ := high_from_theta hθ
  have atAnchor := abs_le.mp (high anchor (by exact_mod_cast ha))
  change -tolerance anchor ≤ D anchor - C ∧ D anchor - C ≤ tolerance anchor at atAnchor
  refine ⟨C,?_⟩
  intro x hx
  by_cases hu : 767135587≤x
  · exact high x hu
  let k := ⌊x⌋₊
  have kl : 2278383≤k := Nat.le_floor (by exact_mod_cast hx)
  have ku : k<767135587 := by
    apply Nat.lt_of_not_ge; intro bad
    exact hu (le_trans (by exact_mod_cast bad : (767135587:ℝ)≤k) (Nat.floor_le (by linarith)))
  have lo : (k:ℝ)≤x := Nat.floor_le (by linarith)
  have top : x≤(k:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have kp : 1<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have xp := kp.trans_le lo
  have tl := tolerance_antitone xp top
  have loglo := log_le_log (log_pos kp) (log_le_log (by linarith : 0<(k:ℝ)) lo)
  have loghi := log_le_log (log_pos xp) (log_le_log (by linarith : 0<x) top)
  obtain ⟨slo,shi⟩ := hf k kl ku
  change |Cutpoints.cumulative k - log (log x) - C| ≤ tolerance x
  exact abs_le.mpr ⟨by linarith only [slo,loghi,atAnchor.1,tl],
    by linarith only [shi,loglo,atAnchor.2,tl]⟩

end
end LegendreP2.DusartReduction
