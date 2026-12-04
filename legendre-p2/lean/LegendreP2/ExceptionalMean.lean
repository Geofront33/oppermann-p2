module

public import LegendreP2.Definitions
public import LegendreP2.MainTerm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Real MeasureTheory Set
noncomputable section

/-- Per-scale weight of an exception, including both shoulder contributions
when the factor 1−ω is incorporated into k. -/
def weight (k n t : ℝ) := (n/t)^5*(2-k*(n/t))
def fullWeight (a k : ℝ) := 2*(1-a^5)/5-k*(1-a^6)/6
private def primitive (k n t : ℝ) := -(2/5)*(n/t)^5+(k/6)*(n/t)^6

private theorem deriv_primitive {k n t : ℝ} (ht : 0<t) :
    HasDerivAt (primitive k n) (weight k n t/t) t := by
  have rat := (hasDerivAt_const t n).div (hasDerivAt_id t) ht.ne'
  apply (((rat.pow 5).const_mul (-(2/5))).add ((rat.pow 6).const_mul (k/6))).congr_deriv
  simp only [weight,id_eq,Pi.div_apply]
  field_simp [ht.ne']; ring_nf; field_simp

private theorem scale_integrable {k n B E : ℝ} (hB : 0<B) (hE : B≤E) :
    IntervalIntegrable (fun t => weight k n t/t) volume B E := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hE]; intro t ht
  have pos := hB.trans_le ht.1
  unfold weight
  fun_prop (disch := positivity)

theorem integral_for_one {k n a : ℝ} (hn : 0<n) (ha : 0<a) (ha' : a≤1) :
    (∫ t in n..(n/a), weight k n t/t) = fullWeight a k := by
  have h : n≤n/a := (le_div_iff₀ ha).mpr (by nlinarith)
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive k n)
    (f':=fun t => weight k n t/t) (a:=n) (b:=n/a)
    (fun t ht => deriv_primitive (hn.trans_le ((uIcc_of_le h) ▸ ht : t∈Icc n (n/a)).1))
    (scale_integrable hn h)
  rw [i]
  unfold primitive fullWeight
  field_simp; ring

def active (a k n t : ℝ) := (Ioc n (n/a)).indicator (fun u => weight k n u/u) t

private theorem active_integrable {k n a B E : ℝ} (hB : 0<B) (hE : B≤E) :
    IntervalIntegrable (active a k n) volume B E := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hE]
  exact (scale_integrable (k:=k) (n:=n) hB hE).1.indicator measurableSet_Ioc

private theorem active_integral {k n a B E : ℝ} (hB : 0<B) (hle : B≤n)
    (ha : 0<a) (ha' : a≤1) (hE : n/a≤E) :
    (∫ t in B..E,active a k n t) = fullWeight a k := by
  have hn := hB.trans_le hle
  have h : n≤n/a := (le_div_iff₀ ha).mpr (by nlinarith)
  rw [←integral_for_one hn ha ha',intervalIntegral.integral_of_le (hle.trans (h.trans hE)),
    intervalIntegral.integral_of_le h]
  unfold active
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hle hE)]

private theorem log_integral {B E c : ℝ} (hb : 0<B) (he : B≤E) :
    (∫ t in B..E,(log t+c)^2/t)=((log E+c)^3-(log B+c)^3)/3 := by
  have cont : ContinuousOn (fun t => (log t+c)^2/t) (uIcc B E) := by
    rw [uIcc_of_le he]; intro t ht; have tp := hb.trans_le ht.1
    fun_prop (disch := positivity)
  have anti (t : ℝ) (ht : t∈uIcc B E) :
      HasDerivAt (fun t => (log t+c)^3/3) ((log t+c)^2/t) t := by
    have tp := hb.trans_le ((uIcc_of_le he) ▸ ht : t∈Icc B E).1
    apply ((((hasDerivAt_log tp.ne').add_const c).pow 3).div_const 3).congr_deriv
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt anti cont.intervalIntegrable]; ring

/-- Integrate the paper's short-interval mean-square bound in the scale.
The set can be any finite set of actual exceptions with the given endpoints. -/
theorem count_of_scale_bounds (S : Finset ℕ) {a k B E c K : ℝ}
    (ha : 0<a) (ha' : a≤1) (hb : 0<B) (he : B≤E)
    (endpoints : ∀ n∈S, B≤n ∧ n/a≤E)
    (scales : ∀ t∈Icc B E, (∑ n∈S,active a k n t) ≤ K*((log t+c)^2/t)) :
    S.card*fullWeight a k ≤ K*(((log E+c)^3-(log B+c)^3)/3) := by
  have ai (n : ℕ) := active_integrable (a:=a) (k:=k) (n:=(n:ℝ)) hb he
  have li : IntervalIntegrable (fun t => K*((log t+c)^2/t)) volume B E := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he]; intro t ht; have tp := hb.trans_le ht.1
    fun_prop (disch := positivity)
  have si : IntervalIntegrable (fun t => ∑ n∈S,active a k n t) volume B E := by
    have h : (fun t => ∑ n∈S,active a k n t) = ∑ n∈S,active a k n := by funext t; simp only [Finset.sum_apply]
    rw [h]; exact IntervalIntegrable.sum S (fun n _ => ai n)
  have m := intervalIntegral.integral_mono_on he si li scales
  rw [intervalIntegral.integral_finsetSum (fun n (_ : n∈S) => ai n),intervalIntegral.integral_const_mul,log_integral hb he] at m
  rw [Finset.sum_congr rfl (fun n (hn : n∈S) => active_integral (k:=k) hb (endpoints n hn).1 ha ha' (endpoints n hn).2)] at m
  simpa only [Finset.sum_const,nsmul_eq_mul] using m

private theorem log_two_sharp : (0.693147180559:ℝ)≤log 2 ∧ log 2≤0.693147180561 := by
  have h := MainTerm.log_bounds 2 0.693147180559 0.693147180561 14 (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact ⟨h.1.le,h.2.le⟩

private theorem log_c_sharp : (0.328554065721:ℝ)≤log (2.0001/1.44) ∧ log (2.0001/1.44)≤0.328554065724 := by
  have h := MainTerm.log_bounds (2.0001/1.44) 0.328554065721 0.328554065724 9 (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact ⟨h.1.le,h.2.le⟩

def shoulderFactor : ℝ :=
  1.44*(1-2*(0.99999999-0.002314)^3/(3*4.068*0.99999999^2))
def shoulderConstant : ℝ :=
  2.2258*(1+1.44/2^220)*(1+1/2^220)^4/(1.44*0.99999999^2)

noncomputable def exceptions (B E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico B E).filter (fun n => ¬InSquare n)

set_option exponentiation.threshold 2048 in
/-- Integer cutoff for the actual exceptional set, conditional on the
preceding RH mean-square and the two local shoulder estimates as combined
in the paper's scale inequality. -/
theorem shoulder_count
    (scales : ∀ t∈Icc (2^220:ℝ) (2^539),
      (∑ n∈exceptions (2^220) (2^537),active (1/4) shoulderFactor n t) ≤
      shoulderConstant*((log t+log (2.0001/1.44))^2/t)) :
    (exceptions (2^220) (2^537)).card ≤ 126313457 := by
  classical
  let S := exceptions (2^220) (2^537)
  have e (n : ℕ) (hn : n∈S) : (2^220:ℝ)≤n ∧ (n:ℝ)/(1/4)≤2^539 := by
    have rng := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    constructor
    · exact_mod_cast rng.1
    · have hi : (n:ℝ)≤2^537 := by exact_mod_cast rng.2.le
      exact (div_le_div_of_nonneg_right hi (by norm_num)).trans (by norm_num)
  have m := count_of_scale_bounds S (by norm_num : (0:ℝ)<1/4) (by norm_num) (by positivity : (0:ℝ)<2^220)
    (by norm_num : (2^220:ℝ)≤2^539) e scales
  rw [Real.log_pow,Real.log_pow] at m
  obtain ⟨l,u⟩ := log_two_sharp
  obtain ⟨l',u'⟩ := log_c_sharp
  have top : 539*log 2+log (2.0001/1.44)≤539*0.693147180561+0.328554065724 := by linarith
  have bot : (220*0.693147180559+0.328554065721:ℝ)≤220*log 2+log (2.0001/1.44) := by linarith
  have t₃ := pow_le_pow_left₀ (by linarith : 0≤539*log 2+log (2.0001/1.44)) top 3
  have b₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤220*0.693147180559+0.328554065721) bot 3
  have z := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub t₃ b₃) (by norm_num : (0:ℝ)≤3))
    (by norm_num [shoulderConstant] : 0≤shoulderConstant)
  change S.card≤126313457
  by_contra! bad
  have ge : (126313458:ℝ)≤S.card := by exact_mod_cast (show 126313458≤S.card by omega)
  have w : 0≤fullWeight (1/4) shoulderFactor := by norm_num [fullWeight,shoulderFactor]
  have low := mul_le_mul_of_nonneg_right ge w
  simp only [Nat.cast_ofNat] at m
  have impossible := (low.trans m).trans z
  norm_num [fullWeight,shoulderFactor,shoulderConstant] at impossible

/-- The manuscript's numerator sums over every actual exception in the
closed scale window U/4 ≤ n ≤ U, before the integration factor 1/U. -/
noncomputable def closedScaleSet (U : ℝ) := exceptions ⌈(1/4:ℝ)*U⌉₊ (⌊U⌋₊+1)

private theorem weight_nonneg {U n : ℝ} (hU : 0<U) (hn : 0≤n) (hu : n≤U) :
    0≤weight shoulderFactor n U := by
  have r₀ := div_nonneg hn hU.le
  have r₁ := (div_le_one hU).mpr hu
  have k₀ : 0≤shoulderFactor := by norm_num [shoulderFactor]
  have k₁ : shoulderFactor≤2 := by norm_num [shoulderFactor]
  unfold weight
  exact mul_nonneg (pow_nonneg r₀ _) (by nlinarith only [mul_nonneg k₀ (sub_nonneg.mpr r₁),k₁])

set_option exponentiation.threshold 2048 in
/-- The exact closed-endpoint per-scale inequality from the paper implies
the interval exception count. No assumption about exceptions outside the
reported range is needed. -/
theorem shoulder_count_closed
    (scales : ∀ U∈Icc (2^220:ℝ) (2^539),
      (∑ n∈closedScaleSet U,weight shoulderFactor n U) ≤
      shoulderConstant*(log (2.0001*U/1.44))^2) :
    (exceptions (2^220) (2^537)).card ≤ 126313457 := by
  classical
  apply shoulder_count
  intro U hu
  have up : 0<U := (by positivity : (0:ℝ)<2^220).trans_le hu.1
  let S := exceptions (2^220) (2^537)
  let W := S.filter (fun n : ℕ => (1/4:ℝ)*U≤n ∧ (n:ℝ)≤U)
  have sub : W ⊆ closedScaleSet U := by
    intro n hn
    obtain ⟨hm,hl,hh⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hl,Nat.lt_succ_of_le (Nat.le_floor hh)⟩,
      (Finset.mem_filter.mp hm).2⟩
  have mass := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => weight shoulderFactor n U) sub (by
    intro n hn _
    have hi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    exact weight_nonneg up (Nat.cast_nonneg _) ((by exact_mod_cast Nat.le_of_lt_succ hi : (n:ℝ)≤⌊U⌋₊).trans (Nat.floor_le up.le)))
  have sumle : (∑ n∈S,active (1/4) shoulderFactor n U) ≤ (∑ n∈W,weight shoulderFactor n U)/U := by
    rw [Finset.sum_div]
    dsimp only [W]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n _
    by_cases ha : U∈Ioc (n:ℝ) ((n:ℝ)/(1/4))
    · have band : (1/4:ℝ)*U≤n ∧ (n:ℝ)≤U :=
        ⟨by linarith only [(le_div_iff₀ (by norm_num : (0:ℝ)<1/4)).mp ha.2],ha.1.le⟩
      rw [active,Set.indicator_of_mem ha,if_pos band]
    · rw [active,Set.indicator_of_notMem ha]
      split_ifs with h
      · exact div_nonneg (weight_nonneg up (Nat.cast_nonneg _) h.2) up.le
      · exact le_rfl
  have logs : log (2.0001*U/1.44)=log U+log (2.0001/1.44) := by
    rw [show 2.0001*U/1.44=U*(2.0001/1.44) by ring,Real.log_mul up.ne' (by norm_num)]
  apply sumle.trans (le_trans (div_le_div_of_nonneg_right (mass.trans (scales U hu)) up.le) ?_)
  rw [logs]; ring_nf; rfl

/-- Integer spacing of bases of higher powers in a dilated square interval.
The shift is arbitrary, so the same estimate treats the wider interval used
for prime powers crossing a square endpoint. -/
theorem translated_power {m a k d : ℕ} (ha : 1≤a) (hk : 2≤k) (hd : 1≤d)
    (hm : m^2≤d*a^k) (s : ℕ) : (m+s)^2≤d*(a+s)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  let A := d*a^j
  have ap : 1≤A := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (by omega : 0<d) (pow_pos (by omega : 0<a) _)))
  have h : m^2≤A*a^2 := by simpa [A,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm
  have aa : A*a^2≤(A*a)^2 := by
    have hr := Nat.mul_le_mul_right (A*a^2) ap
    simpa [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hr
  have ma : m≤A*a := by
    by_contra! bad
    exact (not_lt_of_ge (h.trans aa)) (Nat.pow_lt_pow_left bad (by decide))
  have scaled : (m+s)^2≤A*(a+s)^2 := by
    have cross := Nat.mul_le_mul_right (2*s) ma
    have add := Nat.mul_le_mul_right (s^2) ap
    nlinarith only [h,cross,add]
  apply scaled.trans
  have mono := Nat.pow_le_pow_left (Nat.le_add_right a s) j
  have hs := Nat.mul_le_mul_left (d*(a+s)^2) mono
  simpa [A,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hs

theorem at_most_one_base {n k d a b : ℕ} (hk : 2≤k) (hd : 1≤d) (ha : 1≤a)
    (hab : a<b) (hl : n^2≤d*a^k) : (n+1)^2≤d*b^k :=
  (translated_power ha hk hd hl 1).trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hab k))

theorem at_most_four_bases {n k a b : ℕ} (hk : 2≤k) (ha : 1≤a)
    (hl : n^2≤a^k) (hu : b^k≤(n+3)^2) : b<a+4 := by
  by_contra! bad
  have inc := translated_power (d:=1) ha hk (by decide) (by simpa using hl) 4
  simp only [one_mul] at inc
  have impossible := inc.trans ((Nat.pow_le_pow_left bad k).trans hu)
  exact impossible.not_gt (Nat.pow_lt_pow_left (by omega : n+3<n+4) (by decide))

/-- For d=1 or prime, any prime in a contained short interval directly
contradicts that the original square interval is exceptional. -/
theorem exception_excludes_prime {n d p : ℕ} (missing : ¬InSquare n)
    (hd : d=1 ∨ d.Prime) (hp : p.Prime) (hl : n^2<d*p) (hu : d*p<(n+1)^2) : False := by
  apply missing
  refine ⟨d*p,hl,hu,?_⟩
  rcases hd with rfl|pd
  · exact Or.inl (by simpa using hp)
  · exact Or.inr ⟨d,p,pd,hp,rfl⟩

end
end LegendreP2.ExceptionalMean
