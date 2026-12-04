module

public import LegendreP2.DusartReduction
public import LegendreP2.PrimeMass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Real MeasureTheory DusartReduction
noncomputable section

/-- The fourth-power entry of Dusart's Theorem 4.2. -/
def Theta4 : Prop := ∀ t : ℝ, 2≤t → |Chebyshev.theta t-t| ≤ 151.3*t/log t^4

/-- The endpoint term in summation by parts on a quarter-bit block. -/
theorem endpoint_pos (theta : Theta4) {L t : ℝ} (ht : 2≤t) (hl : 0<L) (hlog : L≤log t) :
    |g t*E t| ≤ 151.3/L^5 := by
  have tp : 0<t := by linarith
  have lp : 0<log t := by linarith
  have pos : 0<L := by linarith
  rw [abs_mul,abs_of_nonneg (by unfold g; positivity : 0≤g t)]
  calc
    _ ≤ g t*(151.3*t/log t^4) := mul_le_mul_of_nonneg_left (theta t ht) (by unfold g; positivity)
    _ = 151.3/log t^5 := by unfold g; field_simp
    _ ≤ _ := by gcongr

theorem endpoint (theta : Theta4) {L t : ℝ} (ht : 2≤t) (hl : 26≤L) (hlog : L≤log t) :
    |g t*E t| ≤ 151.3/L^5 :=
  endpoint_pos theta ht (by linarith) hlog

private theorem kernel_bound (theta : Theta4) {L t : ℝ} (ht : 2≤t) (hl : 26≤L) (hlog : L≤log t) :
    |kernel t*E t| ≤ (302.6/L^5)*t⁻¹ := by
  have tp : 0<t := by linarith
  have lp : 0<log t := by linarith
  have pos : 0<L := by linarith
  have kp : 0≤kernel t := by unfold kernel; positivity
  rw [abs_mul,abs_of_nonneg kp]
  calc
    _ ≤ kernel t*(151.3*t/log t^4) := mul_le_mul_of_nonneg_left (theta t ht) kp
    _ ≤ (2*log t/(t^2*log t^2))*(151.3*t/log t^4) := by
      unfold kernel
      gcongr
      linarith
    _ = (302.6/log t^5)*t⁻¹ := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The actual reciprocal-prime sum minus the logarithmic integral on
(a,b]. The allowance includes both endpoints and the entire integral. -/
theorem reciprocal_error (theta : Theta4) {a b L : ℝ}
    (ha : 2≤a) (hab : a≤b) (hl : 26≤L) (hlog : L≤log a)
    (width : log (b/a)≤0.7) : |D b-D a|≤650/L^5 := by
  have pa : 0<a := by linarith
  have pb := pa.trans_le hab
  have lpos : 0<L := by linarith
  have bound (t : ℝ) (ht : t∈Set.Icc a b) : L≤log t := hlog.trans (log_le_log pa ht.1)
  have cont : ContinuousOn kernel (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := pa.trans_le ht.1
    have lp : 0<log t := by linarith [bound t ht]
    unfold kernel
    fun_prop (disch := positivity)
  have intr : IntervalIntegrable (fun t => kernel t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul cont
  have invcont : ContinuousOn (fun t : ℝ => (302.6/L^5)*t⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := pa.trans_le ht.1
    fun_prop (disch := positivity)
  have main : |∫ t in a..b,kernel t*E t| ≤ (302.6/L^5)*0.7 := calc
    _ ≤ ∫ t in a..b,|kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b,(302.6/L^5)*t⁻¹ := by
      apply intervalIntegral.integral_mono_on hab intr.abs invcont.intervalIntegrable
      exact fun t ht => kernel_bound theta (ha.trans ht.1) hl (bound t ht)
    _ = (302.6/L^5)*log (b/a) := by
      rw [intervalIntegral.integral_const_mul,integral_inv (Set.notMem_uIcc_of_lt pa pb)]
    _ ≤ _ := mul_le_mul_of_nonneg_left width (by positivity)
  rw [difference (by linarith) hab]
  calc
    _ ≤ |g b*E b-g a*E a|+|∫ t in a..b,kernel t*E t| := abs_add_le .. 
    _ ≤ (151.3/L^5+151.3/L^5)+(302.6/L^5)*0.7 := by
      apply add_le_add _ main
      exact (abs_sub _ _).trans (add_le_add (endpoint theta (ha.trans hab) hl (hlog.trans (log_le_log pa hab)))
        (endpoint theta ha hl hlog))
    _ ≤ _ := by field_simp; norm_num

theorem log_bounds {x : ℝ} (hx : 0≤x) :
    x-x^2/2≤log (1+x) ∧ log (1+x)≤x-x^2/2+x^3/3 := by
  constructor
  · apply le_trans _ (Real.le_log_one_add_of_nonneg hx)
    apply (le_div_iff₀ (by linarith : 0<x+2)).mpr
    nlinarith [pow_nonneg hx 3]
  · let f := fun t:ℝ => t-t^2/2+t^3/3-log (1+t)
    have der (t : ℝ) (ht : 0≤t) : HasDerivAt f (t^3/(1+t)) t := by
      have d := hasDerivAt_id t
      have nz : 1+t≠0 := by linarith
      apply (((d.sub ((d.pow 2).div_const 2)).add ((d.pow 3).div_const 3)).sub ((d.const_add 1).log nz)).congr_deriv
      simp only [id_eq, Nat.cast_ofNat]
      field_simp
      ring
    have mono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (der t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : 0≤t := interior_subset ht
        rw [(der t ht').deriv]
        positivity
    have h := mono (show (0:ℝ)∈Set.Ici 0 by simp) (show x∈Set.Ici (0:ℝ) from hx) hx
    simp [f] at h
    linarith

def boundary (k : ℕ) : ℝ := (2:ℝ)^((k:ℝ)/4)

def block (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊boundary a⌋₊ ⌊boundary b⌋₊).filter Nat.Prime

theorem boundary_log (k : ℕ) : log (boundary k)=(k:ℝ)/4*log 2 := by
  rw [boundary, log_rpow (by norm_num)]

private theorem not_prime_boundary (k : ℕ) (hk : 4<k) {p : ℕ} (hp : p.Prime) :
    (p:ℝ)≠boundary k := by
  have eqn : boundary k=Cutpoints.edge ((32*k:ℕ):ℝ) := by
    unfold boundary Cutpoints.edge
    push_cast
    congr 1
    ring
  rw [eqn]
  exact PrimeMass.no_endpoint_prime hp (by omega)

theorem mem_block {a b p : ℕ} (ha : 4<a) (hab : a≤b) :
    p∈block a b ↔ p.Prime ∧ boundary a≤p ∧ (p:ℝ)<boundary b := by
  have bp (k : ℕ) : 0≤boundary k := Real.rpow_nonneg (by norm_num) _
  simp only [block,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt (bp a),Nat.le_floor_iff (bp b)]
  constructor
  · rintro ⟨⟨l,r⟩,hp⟩
    exact ⟨hp,l.le,lt_of_le_of_ne r (not_prime_boundary b (by omega) hp)⟩
  · rintro ⟨hp,l,r⟩
    exact ⟨⟨lt_of_le_of_ne l (not_prime_boundary a ha hp).symm,r.le⟩,hp⟩

theorem block_geometry {a b : ℕ} (hab : a<b) (span : b≤a+4) (minLog : 26≤69*a/400) :
    2≤boundary a ∧ boundary a≤boundary b ∧ ((69*a/400:ℕ):ℝ)≤log (boundary a) ∧
    log (boundary b/boundary a)≤0.7 ∧
    log (log (boundary b))-log (log (boundary a))=log (1+((b:ℝ)-a)/a) := by
  have aLarge : 100≤a := by omega
  have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have ha : (2:ℝ) ≤ boundary a := by
    calc (2:ℝ) = 2^(1:ℝ) := (rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
           have h : (4:ℝ)≤a := by exact_mod_cast (show 4≤a by omega)
           linarith)
  have ab : boundary a≤boundary b := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have ba : 0<boundary a := by linarith
  have bb := ba.trans_le ab
  have L := (Nat.div_mul_le_self (69*a) 400)
  have d : ((69*a/400:ℕ):ℝ)*400≤69*(a:ℝ) := by exact_mod_cast L
  have base : ((69*a/400:ℕ):ℝ)≤log (boundary a) := by
    rw [boundary_log]
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  have s : (b:ℝ)≤a+4 := by exact_mod_cast span
  have short : log (boundary b/boundary a)≤0.7 := by
    rw [Real.log_div bb.ne' ba.ne',boundary_log,boundary_log]
    nlinarith [mul_nonneg (sub_nonneg.mpr s) (Real.log_pos (by norm_num : (1:ℝ)<2)).le,Real.log_two_lt_d9]
  have ratio : log (log (boundary b))-log (log (boundary a))=log (1+((b:ℝ)-a)/a) := by
    rw [←Real.log_div (log_pos (by linarith : 1<boundary b)).ne' (log_pos (by linarith : 1<boundary a)).ne',
      boundary_log,boundary_log]
    congr 1
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne',ap.ne']
    ring
  exact ⟨ha,ab,base,short,ratio⟩

/-- Outward bounds for the unweighted reciprocal mass in the actual half-open
quarter-bit score cell, as used by both pair estimators. -/
theorem block_bounds (theta : Theta4) {a b : ℕ} (hab : a<b) (span : b≤a+4)
    (minLog : 26≤69*a/400) :
    let L : ℝ := (69*a/400:ℕ)
    let x : ℝ := ((b:ℝ)-a)/a
    let mass := ∑ p∈block a b,(1:ℝ)/p
    x-x^2/2-650/L^5 ≤ mass ∧ mass ≤ x-x^2/2+x^3/3+650/L^5 := by
  dsimp only
  obtain ⟨ha,ab,base,short,ratio⟩ := block_geometry hab span minLog
  have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have err := abs_le.mp (reciprocal_error theta ha ab (by exact_mod_cast minLog) base short)
  have lb := log_bounds (by apply div_nonneg _ ap.le; exact sub_nonneg.mpr (by exact_mod_cast hab.le) :
    0≤((b:ℝ)-a)/a)
  rw [show (∑ p∈block a b,(1:ℝ)/p) = _ from PrimeMass.bin_eq (Nat.floor_mono ab)]
  unfold D at err
  constructor <;> linarith only [err.1,err.2,lb.1,lb.2,ratio]

end
end LegendreP2.DyadicPrimeMass
