import OccupiedNarrowBandEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Batteries.Tactic.OpenPrivate

/-! Cumulative harmonic prime mass bounds a coupled pair by a single
triangular integral. The cumulative counting error is paid once. -/

namespace OppermannP2.JointPivotPrimeMass

open Finset Real MeasureTheory
open HeadTailPairDensity (primeBand mem_primeBand)

open OccupiedNarrowBandEnergy (band_harmonic)
open LegendreP2.DyadicPrimeMass (Theta4)
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates
open scoped Classical

noncomputable section

/-- Pay for every atom by the integral of its remaining decreasing
weight. An additive cumulative error occurs only once in the resulting integral. -/
theorem cumulative_weight_bound {S : Finset ℕ} (coord mass : ℕ → ℝ) {a b e : ℝ}
    (ab : a ≤ b) (support : ∀ p ∈ S, coord p ∈ Set.Icc a b)
    {K : ℝ → ℝ} (kernel : ContinuousOn K (Set.uIcc a b))
    (knn : ∀ t ∈ Set.Icc a b, 0 ≤ K t)
    (logCont : ContinuousOn (fun t : ℝ => log (t/a)) (Set.uIcc a b))
    (cumulative : ∀ t ∈ Set.Icc a b, ∑ p ∈ S.filter (fun p => coord p < t), mass p ≤ log (t/a)+e) :
    (∑ p ∈ S, mass p*(∫ t in coord p..b, K t)) ≤ ∫ t in a..b, (log (t/a)+e)*K t := by
  let W (p : ℕ) (t : ℝ) := (Set.Ioi (coord p)).indicator (fun t => mass p*K t) t
  have integ (p : ℕ) : IntervalIntegrable (W p) volume a b := by
    have ordinary : IntervalIntegrable (fun t => mass p*K t) volume a b :=
      (continuousOn_const.mul kernel).intervalIntegrable
    constructor
    · simpa only [W] using ordinary.1.indicator (t := Set.Ioi (coord p)) measurableSet_Ioi
    · simpa only [W] using ordinary.2.indicator (t := Set.Ioi (coord p)) measurableSet_Ioi
  have payoff (p : ℕ) (hp : p ∈ S) :
      (∫ t in a..b, W p t) = mass p*(∫ t in coord p..b, K t) := by
    have ends := support p hp
    have equal : Set.Ioi (coord p) ∩ Set.Ioc a b = Set.Ioc (coord p) b := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ends.1.trans_lt h.1,h.2⟩⟩
    unfold W
    rw [intervalIntegral.integral_of_le ab, MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, equal, ←intervalIntegral.integral_of_le ends.2,
      intervalIntegral.integral_const_mul]
  have point (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∑ p ∈ S, W p t ≤ (log (t/a)+e)*K t := by
    have changeSum : (∑ p ∈ S, W p t) =
        (∑ p ∈ S.filter (fun p => coord p < t), mass p)*K t := by
      rw [sum_mul,sum_filter]
      refine sum_congr rfl fun p hp => ?_
      by_cases h : coord p < t <;> simp [W,Set.indicator, h]
    rw [changeSum]
    exact mul_le_mul_of_nonneg_right (cumulative t ht) (knn t ht)
  calc
    _ = ∑ p ∈ S, ∫ t in a..b, W p t :=
      sum_congr rfl (fun p hp => (payoff p hp).symm)
    _ = ∫ t in a..b, ∑ p ∈ S, W p t :=
      (intervalIntegral.integral_finsetSum (fun p _ => integ p)).symm
    _ ≤ _ := intervalIntegral.integral_mono_on ab
      (by
        rw [show (fun t => ∑ p ∈ S, W p t) = ∑ p ∈ S, W p by
          funext t
          rw [Finset.sum_apply]]
        exact IntervalIntegrable.sum S (fun p _ => integ p))
      (((logCont.add continuousOn_const).mul kernel).intervalIntegrable) point

def intervalError (a : ℝ) : ℝ :=
  ExplicitPrimeEstimates.reciprocalRadius a+exp (-a)

def innerTop (v a x : ℝ) : ℝ := (v+1)*a-v*x

def mass (v a ell : ℝ) : ℝ :=
  ∑ p ∈ primeBand ell a,
    (1/(p:ℝ))*NarrowBandEnergy.harmonic (primeBand (log (p:ℝ)) (innerTop v a (log (p:ℝ))))

def triangle (v a ell : ℝ) : ℝ :=
  (v+1)*(a/ell-1-log (a/ell))+
    (log (innerTop v a ell/ell)+log (a/ell)+intervalError ell)*intervalError ell

def sharpTriangle (v a ell : ℝ) : ℝ :=
  (v+1)/2*log (a/ell)^2+
    (log (innerTop v a ell/ell)+log (a/ell)+intervalError ell)*intervalError ell

theorem prime_log_region {a b : ℝ} {p : ℕ} (pIn : p ∈ primeBand a b) :
    p.Prime ∧ a ≤ log (p:ℝ) ∧ log (p:ℝ) ≤ b := by
  obtain ⟨prime,lo,hi⟩ := mem_primeBand.mp pIn
  exact ⟨prime,(le_log_iff_exp_le (Nat.cast_pos.mpr prime.pos)).mpr lo,
    (log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mpr hi⟩

theorem mem_prime_log_region {a b : ℝ} {p : ℕ} (pp : p.Prime)
    (lo : a ≤ log (p:ℝ)) (hi : log (p:ℝ) ≤ b) : p ∈ primeBand a b := by
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  exact mem_primeBand.mpr ⟨pp,(le_log_iff_exp_le pos).mp lo,(log_le_iff_le_exp pos).mp hi⟩

theorem mass_le_sharp_triangle (theta : Theta4) {v a ell : ℝ} (v0 : 0 ≤ v) (ell4 : 4 ≤ ell)
    (ella : ell ≤ a) : mass v a ell ≤ sharpTriangle v a ell := by
  let P := primeBand ell a
  let E := intervalError ell
  let T := innerTop v a ell
  let w (p : ℕ) := (1/(p:ℝ))
  let x (p : ℕ) := log (p:ℝ)
  have ellp : 0 < ell := by linarith only [ell4]
  have reg (p : ℕ) (hp : p ∈ P) : x p ∈ Set.Icc ell a :=
    (prime_log_region hp).2
  have cumulative (t : ℝ) (ht : t ∈ Set.Icc ell a) :
      (∑ p ∈ P.filter (fun p => x p < t), w p) ≤ log (t/ell)+E := by
    have sub : P.filter (fun p => x p < t) ⊆ primeBand ell t := by
      intro p hp
      obtain ⟨member,h⟩ := mem_filter.mp hp
      exact mem_prime_log_region (prime_log_region member).1 (reg p member).1 h.le
    refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by unfold w; positivity)).trans ?_
    simpa only [w,NarrowBandEnergy.harmonic,E,intervalError,add_assoc] using band_harmonic theta ell4 ht.1
  let K (t : ℝ) := t⁻¹+v/(innerTop v a t)
  have xPos (t : ℝ) (ht : t ∈ Set.Icc ell a) := ellp.trans_le ht.1
  have xTop (t : ℝ) (ht : t ∈ Set.Icc ell a) : t ≤ innerTop v a t := by
    unfold innerTop
    nlinarith only [ht.2,mul_nonneg v0 (sub_nonneg.mpr ht.2)]
  have iPos (t : ℝ) (ht : t ∈ Set.Icc ell a) := (xPos t ht).trans_le (xTop t ht)
  have K0 (t : ℝ) (ht : t ∈ Set.Icc ell a) : 0 ≤ K t :=
    add_nonneg (inv_nonneg.mpr (xPos t ht).le) (div_nonneg v0 (iPos t ht).le)
  have Kcont : ContinuousOn K (Set.uIcc ell a) := by
    rw [Set.uIcc_of_le ella]
    intro t ht
    have affine : ContinuousAt (innerTop v a) t := by
      unfold innerTop
      fun_prop
    exact ((continuousAt_id.inv₀ (xPos t ht).ne').add
      (continuousAt_const.div affine (iPos t ht).ne')).continuousWithinAt
  have logCont : ContinuousOn (fun t : ℝ => log (t/ell)) (Set.uIcc ell a) := by
    rw [Set.uIcc_of_le ella]
    intro t ht
    exact ((continuousAt_id.div_const ell).log
      (div_ne_zero (xPos t ht).ne' ellp.ne')).continuousWithinAt
  have KPrimitive (t : ℝ) (ht : t ∈ Set.Icc ell a) :
      HasDerivAt (fun t : ℝ => log t-log (innerTop v a t)) (K t) t := by
    have affine : HasDerivAt (innerTop v a) (-v) t := by
      unfold innerTop
      convert (hasDerivAt_const t ((v+1)*a)).sub ((hasDerivAt_id t).const_mul v) using 1
      · ext z
        rfl
      · ring
    convert (hasDerivAt_log (xPos t ht).ne').sub (affine.log (iPos t ht).ne') using 1
    simp only [K,neg_div,sub_neg_eq_add]
  have pay (z : ℝ) (hz : z ∈ Set.Icc ell a) :
      (∫ t in z..a, K t) = log (innerTop v a z/z) := by
    have sub : Set.uIcc z a ⊆ Set.uIcc ell a := by
      rw [Set.uIcc_of_le hz.2,Set.uIcc_of_le ella]
      exact fun t ht => ⟨hz.1.trans ht.1,ht.2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => KPrimitive t (Set.uIcc_of_le ella ▸ sub ht))
      (Kcont.mono sub).intervalIntegrable, log_div (iPos z hz).ne' (xPos z hz).ne']
    rw [show innerTop v a a=a by unfold innerTop; ring]
    ring
  have coupling := cumulative_weight_bound x w ella reg Kcont K0 logCont cumulative
  have Lcont : ContinuousOn (fun t : ℝ => log (t/ell)*((v+1)/t)) (Set.uIcc ell a) := by
    apply logCont.mul
    intro t ht
    exact (continuousAt_const.div continuousAt_id
      (xPos t (Set.uIcc_of_le ella ▸ ht)).ne').continuousWithinAt
  have useDerivative (t : ℝ) (ht : t ∈ Set.Icc ell a) : K t ≤ (v+1)/t := by
    have h := div_le_div_of_nonneg_left v0 (xPos t ht) (xTop t ht)
    unfold K
    rw [add_div,one_div]
    linarith only [h]
  have integrated : (∫ t in ell..a, log (t/ell)*K t) ≤
      ∫ t in ell..a, log (t/ell)*((v+1)/t) :=
    intervalIntegral.integral_mono_on ella (logCont.mul Kcont).intervalIntegrable
    Lcont.intervalIntegrable (fun t ht => mul_le_mul_of_nonneg_left (useDerivative t ht)
      (log_nonneg ((le_div_iff₀ ellp).mpr (by simpa using ht.1))))
  have primitive (t : ℝ) (ht : t ∈ Set.uIcc ell a) :
      HasDerivAt (fun x : ℝ => (v+1)/2*log (x/ell)^2) (log (t/ell)*((v+1)/t)) t := by
    have tp := xPos t (Set.uIcc_of_le ella ▸ ht)
    have d : HasDerivAt (fun x : ℝ => log (x/ell)) t⁻¹ t := by
      convert ((hasDerivAt_id t).div_const ell).log (div_ne_zero tp.ne' ellp.ne') using 1
      · rfl
      · simp only [id_eq]
        field_simp
    convert (d.pow 2).const_mul ((v+1)/2) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt primitive Lcont.intervalIntegrable,
    div_self ellp.ne',log_one] at integrated
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at integrated
  have split : (∫ t in ell..a, (log (t/ell)+E)*K t) =
      (∫ t in ell..a, log (t/ell)*K t)+E*log (T/ell) := by
    simp_rw [add_mul]
    have first : IntervalIntegrable (fun t => log (t/ell)*K t) volume ell a :=
      (logCont.mul Kcont).intervalIntegrable
    have second : IntervalIntegrable (fun t => E*K t) volume ell a :=
      (continuousOn_const.mul Kcont).intervalIntegrable
    rw [intervalIntegral.integral_add first second,intervalIntegral.integral_const_mul,
      pay ell ⟨le_rfl,ella⟩]
  rw [split] at coupling
  have total : (∑ p ∈ P, w p) ≤ log (a/ell)+E := by
    simpa only [w,NarrowBandEnergy.harmonic,E,intervalError,add_assoc] using band_harmonic theta ell4 ella
  have E0 : 0 ≤ E := by
    unfold E intervalError ExplicitPrimeEstimates.reciprocalRadius integralRadius
    positivity
  have point (p : ℕ) (hp : p ∈ P) :
      NarrowBandEnergy.harmonic (primeBand (x p) (innerTop v a (x p))) ≤ (∫ t in x p..a,K t)+E := by
    have hx := reg p hp
    rw [pay (x p) hx]
    refine (band_harmonic theta (ell4.trans hx.1) (xTop _ hx)).trans ?_
    have radius := ExplicitPrimeEstimates.reciprocalRadius_antitone ellp hx.1
    have endpoint := exp_le_exp.mpr (neg_le_neg hx.1)
    unfold E intervalError
    linarith only [radius,endpoint]
  have summation : mass v a ell ≤
      (∑ p ∈ P,w p*(∫ t in x p..a,K t))+E*(∑ p ∈ P,w p) := by
    calc
      _ ≤ ∑ p ∈ P, w p*((∫ t in x p..a,K t)+E) :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (point p hp) (by unfold w; positivity)
      _ = _ := by rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro p _; ring
  unfold sharpTriangle
  change _ ≤ (v+1)/2*log (a/ell)^2+(log (T/ell)+log (a/ell)+E)*E
  have err := mul_le_mul_of_nonneg_left total E0
  linarith only [summation,coupling,integrated,err]

theorem sharp_le_triangle {v a ell : ℝ} (v0 : 0 ≤ v) (ellp : 0 < ell)
    (ella : ell ≤ a) : sharpTriangle v a ell ≤ triangle v a ell := by
  have ap := ellp.trans_le ella
  have ratio1 : 1 ≤ a/ell := (le_div_iff₀ ellp).mpr (by simpa using ella)
  have log0 := log_nonneg ratio1
  have Taylor := sum_le_exp_of_nonneg log0 3
  rw [exp_log (div_pos ap ellp)] at Taylor
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,pow_one] at Taylor
  norm_num [Nat.factorial_succ] at Taylor
  have core : (v+1)/2*log (a/ell)^2 ≤ (v+1)*(a/ell-1-log (a/ell)) := by
    have m := mul_le_mul_of_nonneg_left
      (show log (a/ell)^2/2 ≤ a/ell-1-log (a/ell) by linarith only [Taylor])
      (show 0 ≤ v+1 by positivity)
    linarith only [m]
  unfold sharpTriangle triangle
  linarith only [core]

theorem mass_le_triangle (theta : Theta4) {v a ell : ℝ} (v0 : 0 ≤ v) (ell4 : 4 ≤ ell)
    (ella : ell ≤ a) : mass v a ell ≤ triangle v a ell :=
  (mass_le_sharp_triangle theta v0 ell4 ella).trans (sharp_le_triangle v0 (by linarith only [ell4]) ella)

theorem intervalError_antitone {L U : ℝ} (lp : 0 < L) (order : L ≤ U) :
    intervalError U ≤ intervalError L := by
  exact add_le_add (ExplicitPrimeEstimates.reciprocalRadius_antitone lp order)
    (exp_le_exp.mpr (neg_le_neg order))

private theorem intervalError_nonneg {a : ℝ} (ap : 0 < a) : 0 ≤ intervalError a := by
  unfold intervalError ExplicitPrimeEstimates.reciprocalRadius integralRadius
  positivity

/-- Freeze the two logarithmic widths and the endpoint error independently.
The actual height can then grow without changing any scalar input. -/
theorem sharp_triangle_of_quotes {v a ell L E A B : ℝ}
    (v0 : 0 ≤ v) (ellp : 0 < ell) (ella : ell ≤ a) (Lp : 0 < L)
    (lower : intervalError (ell*L) ≤ E)
    (quotA : log (a/ell) ≤ A) (quotB : log (innerTop v a ell/ell) ≤ B) :
    sharpTriangle v (a*L) (ell*L) ≤ (v+1)/2*A^2+(B+A+E)*E := by
  have alo : 0 ≤ log (a/ell) :=
    log_nonneg ((le_div_iff₀ ellp).mpr (by simpa using ella))
  have top : ell ≤ innerTop v a ell := by
    unfold innerTop
    nlinarith only [ella,mul_nonneg v0 (sub_nonneg.mpr ella)]
  have blo : 0 ≤ log (innerTop v a ell/ell) :=
    log_nonneg ((le_div_iff₀ ellp).mpr (by simpa using top))
  have E0 := intervalError_nonneg (mul_pos ellp Lp)
  have rootEq : a*L/(ell*L)=a/ell := by field_simp
  have edgeEq : innerTop v (a*L) (ell*L)/(ell*L)=innerTop v a ell/ell := by
    unfold innerTop
    field_simp
  unfold sharpTriangle
  rw [rootEq,edgeEq]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ alo quotA 2) (by positivity))
    (mul_le_mul (add_le_add (add_le_add quotB quotA) lower) lower E0 ?_)
  linarith only [alo,blo,E0,lower,quotA,quotB]

theorem sharp_triangle_antitone_lower {v a ell upper : ℝ} (v0 : 0 ≤ v)
    (ellp : 0 < ell) (order : ell ≤ upper) (last : upper ≤ a) :
    sharpTriangle v a upper ≤ sharpTriangle v a ell := by
  have up := ellp.trans_le order
  have ap := up.trans_le last
  have endpoint (x : ℝ) (hx : 0 < x) : innerTop v a x/x = (v+1)*(a/x)-v := by
    unfold innerTop
    field_simp
  have root := div_le_div_of_nonneg_left ap.le ellp order
  have alo : 0 < innerTop v a upper/upper := by
    have top : upper ≤ innerTop v a upper := by
      unfold innerTop
      nlinarith only [last,mul_nonneg v0 (sub_nonneg.mpr last)]
    exact div_pos (up.trans_le top) up
  have first := log_le_log (div_pos ap up) root
  have second : log (innerTop v a upper/upper) ≤ log (innerTop v a ell/ell) := by
    apply log_le_log alo
    rw [endpoint upper up,endpoint ell ellp]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left root (by positivity)) _
  simpa only [mul_one,sharpTriangle] using (sharp_triangle_of_quotes (v := v)
    (a := a) (ell := upper) (L := 1) v0 up last (by norm_num)
    (by simpa only [mul_one] using intervalError_antitone ellp order) first second)

#print axioms cumulative_weight_bound
#print axioms mass_le_sharp_triangle
#print axioms mass_le_triangle
#print axioms sharp_triangle_of_quotes

end
end OppermannP2.JointPivotPrimeMass
