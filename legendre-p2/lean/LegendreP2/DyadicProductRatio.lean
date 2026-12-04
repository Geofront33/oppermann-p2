module

public import LegendreP2.DyadicPrimeMass
public import LegendreP2.MertensProduct
public import LegendreP2.DyadicMass

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Real MeasureTheory DusartReduction Finset
noncomputable section

private def radius (t : ℝ) := 151.3*(1/(4*log t^4)+1/(5*log t^5))
private def majorant (t : ℝ) := 151.3*(1+log t)/(t*log t^6)

private theorem decay {t : ℝ} (ht : 1<t) :
    HasDerivAt (fun u => -radius u) (majorant t) t := by
  have p : 0<t := by linarith
  have lp := log_pos ht
  have dl := hasDerivAt_log p.ne'
  have d4 := ((dl.pow 4).const_mul 4).inv (by positivity : (4:ℝ)*log t^4≠0)
  have d5 := ((dl.pow 5).const_mul 5).inv (by positivity : (5:ℝ)*log t^5≠0)
  simp only [radius,one_div]
  apply ((d4.add d5).const_mul 151.3).neg.congr_deriv
  unfold majorant
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Uniform in the length of the interval. Integrating the decaying
Chebyshev error supplies the fourth-power loss for the Euler product. -/
theorem raw_reciprocal_error (theta : Theta4) {a b L : ℝ}
    (ha : 2≤a) (hab : a≤b) (hL : 0<L) (base : L≤log a) :
    |D b-D a|≤151.3*(2.2/L^5+1/(4*L^4)) := by
  have pa : 0<a := by linarith
  have la : 0<log a := by linarith
  have pl : 0<L := by linarith
  have lb := base.trans (log_le_log pa hab)
  have p (t : ℝ) (ht : t∈Set.uIcc a b) : 0<t := by rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
  have l (t : ℝ) (ht : t∈Set.uIcc a b) : 0<log t := by
    rw [Set.uIcc_of_le hab] at ht
    exact la.trans_le (log_le_log pa ht.1)
  have mcont : ContinuousOn majorant (Set.uIcc a b) := by
    intro t ht; have pt := p t ht; have lt := l t ht
    unfold majorant
    fun_prop (disch := positivity)
  have kcont : ContinuousOn kernel (Set.uIcc a b) := by
    intro t ht; have pt := p t ht; have lt := l t ht
    unfold kernel
    fun_prop (disch := positivity)
  have ki : IntervalIntegrable (fun t => kernel t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul kcont
  have budget : |∫ t in a..b,kernel t*E t| ≤ radius a-radius b := calc
    _ ≤ ∫ t in a..b,|kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b,majorant t := by
      apply intervalIntegral.integral_mono_on hab ki.abs mcont.intervalIntegrable
      intro t ht
      have pt := pa.trans_le ht.1
      have lt := la.trans_le (log_le_log pa ht.1)
      have kn : 0≤kernel t := by unfold kernel; positivity
      rw [abs_mul,abs_of_nonneg kn]
      apply (mul_le_mul_of_nonneg_left (theta t (ha.trans ht.1)) kn).trans_eq
      unfold kernel majorant
      field_simp
    _ = _ := by
      have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u => -radius u)
        (fun t (ht : t∈Set.uIcc a b) => decay (by rw [Set.uIcc_of_le hab] at ht; linarith [ht.1])) mcont.intervalIntegrable
      linarith only [eqn]
  have rad : radius a ≤ 151.3*(1/(4*L^4)+1/(5*L^5)) := by unfold radius; gcongr
  have radB : 0≤radius b := by have lp : 0<log b := pl.trans_le lb; unfold radius; positivity
  have A := endpoint_pos theta ha hL base
  have B := endpoint_pos theta (ha.trans hab) hL lb
  rw [difference (by linarith) hab]
  calc
    _ ≤ |g b*E b-g a*E a|+|∫ t in a..b,kernel t*E t| := abs_add_le .. 
    _ ≤ (151.3/L^5+151.3/L^5)+151.3*(1/(4*L^4)+1/(5*L^5)) :=
      add_le_add ((abs_sub _ _).trans (add_le_add B A)) (by linarith only [budget,rad,radB])
    _ = _ := by ring

theorem wide_reciprocal_error (theta : Theta4) {a b L : ℝ}
    (ha : 2≤a) (hab : a≤b) (hL : 26≤L) (base : L≤log a) :
    |D b-D a|≤51/L^4 := by
  apply (raw_reciprocal_error theta ha hab (by linarith) base).trans
  have pos : 0<L := by linarith
  field_simp
  linarith only [hL]

/-- The finite Euler product log error, for the actual set of primes in the
quarter-bit interval. The elementary prime-power correction is bounded using
the integer immediately below the left cutoff. -/
theorem product_log_error (theta : Theta4) {a b : ℕ} {L : ℝ} (ha : 4<a) (hab : a≤b)
    (hL : 26≤L) (base : L≤log (boundary a)) :
    |-(log (BlockSieve.V (block a b)))-log (log (boundary b)/log (boundary a))|≤52/L^4 := by
  let A := boundary a
  let B := boundary b
  have pos : 0<L := by linarith
  have pa : 0<A := Real.rpow_pos_of_pos (by norm_num) _
  have ab : A≤B := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have pb := pa.trans_le ab
  have two : 2≤A := by
    calc (2:ℝ) = 2^(1:ℝ) := (rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
           have h : (4:ℝ)≤a := by exact_mod_cast ha.le
           linarith)
  have la : 0<log A := pos.trans_le base
  have lb := la.trans_le (Real.log_le_log pa ab)
  have err := wide_reciprocal_error theta two ab hL base
  let N := ⌊A⌋₊
  have big : L^4≤(N:ℝ) := by
    have ex := Real.pow_div_factorial_le_exp L pos.le 7
    norm_num [Nat.factorial] at ex
    have exa : exp L≤A := (Real.exp_le_exp.mpr base).trans_eq (Real.exp_log pa)
    have c : (26:ℝ)^3≤L^3 := pow_le_pow_left₀ (by norm_num) hL 3
    have d : (1:ℝ)≤L^4 := one_le_pow₀ (by linarith) 
    have gap : L^4+1≤L^7/5040 := by nlinarith only [d,mul_le_mul_of_nonneg_right c (pow_nonneg pos.le 4)]
    have near : A<(N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [ex,exa,gap,near]
  have npos : 0<N := by exact_mod_cast (pow_pos pos 4).trans_le big
  have bounded := MertensProduct.extra_tail (block a b) npos (fun p hp =>
    ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩)
  have correction : (∑ p∈block a b,MertensProduct.extra p)≤1/L^4 :=
    bounded.trans (by simpa only [one_div] using inv_anti₀ (pow_pos pos 4) big)
  have positive : 0≤∑ p∈block a b,MertensProduct.extra p := by
    apply sum_nonneg
    intro p hp
    have one : (1:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have term := Real.log_le_sub_one_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ one))
    unfold MertensProduct.extra
    linarith
  have split : -log (BlockSieve.V (block a b)) =
      (∑ p∈block a b,(1:ℝ)/p)+(∑ p∈block a b,MertensProduct.extra p) := by
    unfold BlockSieve.V
    rw [Real.log_prod (fun (p:ℕ) (hp:p∈block a b) => (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (mem_filter.mp hp).2.one_lt : (1:ℝ)<p))).ne'),
      ←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    exact sum_congr rfl (fun p _ => by unfold MertensProduct.extra; rw [one_div]; ring)
  have sum := PrimeMass.bin_eq (Nat.floor_mono ab)
  change (∑ p∈block a b,(1:ℝ)/p) = Cutpoints.cumulative ⌊B⌋₊-Cutpoints.cumulative ⌊A⌋₊ at sum
  rw [split,sum,show log (log (boundary b)/log (boundary a))=log (log B)-log (log A) from Real.log_div lb.ne' la.ne']
  apply abs_le.mpr
  have h := abs_le.mp err
  unfold D at h
  have one : 0≤1/L^4 := by positivity
  simp only [div_eq_mul_inv] at h correction one ⊢
  constructor <;> linarith only [h.1,h.2,positive,correction,one]

private theorem multiplier {r L : ℝ} (hr : 0<r) (hL : 26≤L) (h : |log r|≤52/L^4) :
    1-65/L^4 ≤ r ∧ r ≤ 1+65/L^4 := by
  have pos : 0<L := by linarith
  have power : (26:ℝ)^4≤L^4 := pow_le_pow_left₀ (by norm_num) hL 4
  have dl : 0<1-52/L^4 := by
    apply sub_pos.mpr
    apply (div_lt_one (pow_pos pos 4)).mpr
    linarith only [power]
  have e := abs_le.mp h
  have easy := Real.log_le_sub_one_of_pos hr
  have inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at inv
  constructor
  · have a : 52/L^4≤65/L^4 := by gcongr; norm_num
    linarith only [e.1,easy,a]
  · have comp : 1-52/L^4≤r⁻¹ := by linarith only [e.2,inv]
    have val := inv_anti₀ dl comp
    rw [inv_inv] at val
    apply val.trans
    apply (inv_le_comm₀ dl (by positivity : 0<1+65/L^4)).mpr
    rw [inv_le_iff_one_le_mul₀ (by positivity : 0<1+65/L^4)]
    field_simp
    nlinarith only [power]

/-- The ratio and its reciprocal both have the manuscript's relative
allowance 65/L^4. The Euler factors correspond to every prime strictly
below the indicated real cutoff. -/
theorem cutoff_product_ratios (theta : Theta4) {a b : ℕ} {L : ℝ} (ha : 4<a) (hab : a≤b)
    (hL : 26≤L) (base : L≤log (boundary a)) :
    let V := fun k => BlockSieve.V (DyadicMass.primesBelow (boundary k))
    let ratio := (V a/V b)/((b:ℝ)/a)
    (1-65/L^4≤ratio ∧ ratio≤1+65/L^4) ∧
    (1-65/L^4≤ratio⁻¹ ∧ ratio⁻¹≤1+65/L^4) := by
  dsimp only
  let P := DyadicMass.primesBelow (boundary a)
  let Z := DyadicMass.primesBelow (boundary b)
  have two : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have pb : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have ab : boundary a≤boundary b := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have dis : Disjoint P (block a b) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    exact (DyadicMass.mem_primesBelow.mp hp).2.not_ge ((mem_block ha hab).mp hs).2.1
  have split : P∪block a b=Z := by
    ext p
    simp only [P,Z,mem_union,DyadicMass.mem_primesBelow,mem_block ha hab]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans_le ab⟩
      · exact ⟨h.1,h.2.2⟩
    · intro h
      by_cases small : (p:ℝ)<boundary a
      · exact Or.inl ⟨h.1,small⟩
      · exact Or.inr ⟨h.1,le_of_not_gt small,h.2⟩
  have vSplit : BlockSieve.V Z = BlockSieve.V P * BlockSieve.V (block a b) := by
    rw [←split]
    exact Finset.prod_union dis
  have vp : 0<BlockSieve.V P := BlockSieve.V_pos (fun _ h => (DyadicMass.mem_primesBelow.mp h).1)
  have vb : 0<BlockSieve.V (block a b) := BlockSieve.V_pos (fun _ h => (mem_filter.mp h).2)
  have vz : 0<BlockSieve.V Z := BlockSieve.V_pos (fun _ h => (DyadicMass.mem_primesBelow.mp h).1)
  let r := (BlockSieve.V P/BlockSieve.V Z)/((b:ℝ)/a)
  change (1-65/L^4≤r ∧ r≤1+65/L^4) ∧ (1-65/L^4≤r⁻¹ ∧ r⁻¹≤1+65/L^4)
  have rp : 0<r := div_pos (div_pos vp vz) (div_pos pb two)
  have norm : log (boundary b)/log (boundary a)=(b:ℝ)/a := by
    rw [boundary_log,boundary_log]
    field_simp
  have actual : log r = -log (BlockSieve.V (block a b))-log ((b:ℝ)/a) := by
    dsimp [r]
    rw [Real.log_div (div_pos vp vz).ne' (div_pos pb two).ne',
      Real.log_div vp.ne' vz.ne',vSplit,Real.log_mul vp.ne' vb.ne']
    ring
  have h := product_log_error theta ha hab hL base
  rw [norm,←actual] at h
  exact ⟨multiplier rp hL h,multiplier (inv_pos.mpr rp) hL (by simpa [Real.log_inv] using h)⟩

end
end LegendreP2.DyadicPrimeMass
