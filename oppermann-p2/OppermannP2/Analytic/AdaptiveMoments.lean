import OppermannP2.Analytic.AdaptiveCoefficients

/-! The two deficit moments in the archived adaptive sieve. Abel summation
transfers the one-sided physical Chebyshev bound to each prime score block. -/

namespace OppermannP2.AdaptiveMoments

open Finset Real MeasureTheory LegendreP2 AdaptiveWords AdaptiveCoefficients
open DyadicPrimeMass DyadicBlockMachine DyadicRosserSchedule
open scoped Classical

noncomputable section

/-- An upper prime power moment on one interval, with the one-sided
Chebyshev endpoint error paid only once. -/
theorem theta_moment (root : ExplicitPrimeEstimates.ThetaRoot) {a b : ℝ}
    (ha : 1427 ≤ a) (hab : a ≤ b) (hb : b ≤ 10^19) {k : ℕ} (hk : 0 < k) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)^k*log p) ≤
      (b^(k+1)-a^(k+1))/(k+1) + 1.95*sqrt b*b^k := by
  let f (t : ℝ) := t^k
  let d (t : ℝ) := (k:ℝ)*t^(k-1)
  let E := 1.95*sqrt b
  let moment (p : ℕ) := DusartReduction.moment p
  have co : Continuous d := by unfold d; fun_prop
  have der (t : ℝ) : HasDerivAt f (d t) t := by
    exact hasDerivAt_pow k t
  have dd : IntegrableOn (deriv f) (Set.Icc a b) :=
    (co.continuousOn.integrableOn_Icc).congr (Filter.Eventually.of_forall (fun t => (der t).deriv.symm))
  have abel := sum_mul_eq_sub_sub_integral_mul moment (by linarith : 0 ≤ a) hab
    (fun t _ => (der t).differentiableAt) dd
  have cum (t : ℝ) : (∑ p ∈ Icc 0 ⌊t⌋₊, moment p) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
    rfl
  simp only [cum] at abel
  rw [←intervalIntegral.integral_of_le hab] at abel
  have der_eq : (∫ t in a..b, deriv f t*Chebyshev.theta t) = ∫ t in a..b, d t*Chebyshev.theta t := by
    apply intervalIntegral.integral_congr
    intro t _
    change deriv f t * _ = d t * _
    rw [(der t).deriv]
  rw [der_eq] at abel
  have term : (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f p * moment p) =
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)^k*log p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [h, f, moment, DusartReduction.moment]
  rw [term] at abel
  have below (t : ℝ) (ht : t ∈ Set.Icc a b) : t-E ≤ Chebyshev.theta t := by
    have H := (root t (ha.trans ht.1) (ht.2.trans hb)).1
    have mono := mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.2) (by norm_num : (0:ℝ) ≤ 1.95)
    unfold E
    unfold DusartReduction.E at H
    linarith only [H,mono]
  have lowInt : (∫ t in a..b, d t*(t-E)) ≤ ∫ t in a..b, d t*Chebyshev.theta t := by
    apply intervalIntegral.integral_mono_on hab
      ((co.mul (continuous_id.sub continuous_const)).intervalIntegrable ..)
      (Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul co.continuousOn)
    intro t ht
    have tp : 0 ≤ t := by linarith only [ha,ht.1]
    exact mul_le_mul_of_nonneg_left (below t ht) (by unfold d; positivity)
  let F (t : ℝ) := (k:ℝ)/(k+1)*t^(k+1)-E*f t
  have primitive (t : ℝ) : HasDerivAt F (d t*(t-E)) t := by
    have P := ((hasDerivAt_id t).pow (k+1)).const_mul ((k:ℝ)/(k+1))
    have H := P.sub ((der t).const_mul E)
    apply H.congr_deriv
    simp only [id_eq,mul_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    unfold d
    rw [show t^k=t^(k-1)*t from (Nat.sub_add_cancel (by omega : 1≤k)) ▸ pow_succ t (k-1)]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive t)
    ((co.mul (continuous_id.sub continuous_const)).intervalIntegrable ..)] at lowInt
  have Hb := (root b (ha.trans hab) hb).2
  have last := mul_le_mul_of_nonneg_left (show Chebyshev.theta b ≤ b by
    unfold DusartReduction.E at Hb; linarith only [Hb]) (show 0 ≤ f b by
    unfold f; exact pow_nonneg (by linarith only [ha,hab]) k)
  have first := mul_le_mul_of_nonneg_left (below a ⟨le_rfl,hab⟩) (by
    change 0 ≤ f a
    unfold f; exact pow_nonneg (by linarith only [ha]) k)
  rw [abel]
  refine le_trans (b:=b*f b - (a-E)*f a - (F b-F a)) ?_ ?_
  · linarith only [last,first,lowInt]
  · apply le_of_eq
    unfold F f E
    rw [pow_succ b k, pow_succ a k]
    field_simp
    ring

/-- `strong=false` is the half-deficit weight and `strong=true` is the full one. -/
def degree (strong : Bool) : ℕ := if strong then 4 else 2

def integralNumerator (strong : Bool) : ℕ := if strong then 125 else 147

def logFloor (k : ℕ) : ℕ := 69*k/400

/-- The archived deficit moment word for score `k+1`. -/
def massWord (k : ℕ) (strong : Bool) : ℕ :=
  Elementary.up (integralNumerator strong*unit) (1000*logFloor k) +
    Elementary.up (3026*unit) (10*(logFloor k)^5)

def weight (strong : Bool) (p : ℕ) : ℝ :=
  (p:ℝ)⁻¹*(2:ℝ)^(-(degree strong:ℝ)/4*DeficitSupport.primeDeficit p)

private theorem cast_bound (k : ℕ) : (logFloor k:ℝ) ≤ log (boundary k) := by
  rw [boundary_log]
  have h : ((logFloor k:ℝ)*400) ≤ 69*(k:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (69*k) 400
  linarith only [h,mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]

private theorem boundary_mono : Monotone boundary := by
  intro a b h
  unfold boundary
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))

private theorem floor_root (k : ℕ) : (2:ℝ)^(k/8:ℕ) ≤ sqrt (boundary k) := by
  rw [sqrt_eq_rpow,boundary,←rpow_mul (by norm_num : (0:ℝ)≤2),←rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h : ((k/8:ℕ):ℝ)*8 ≤ (k:ℝ) := by exact_mod_cast Nat.div_mul_le_self k 8
  linarith only [h]

private theorem error_check : ∀ j : Fin 160,
    let k := 88+j.val
    0 < logFloor k ∧ 1950*(logFloor k)^4 ≤ 302600*2^((k+1)/8) := by decide +kernel

private theorem error_le {k : ℕ} (lo : 88 ≤ k) (hi : k+1 ≤ 248) :
    0 < logFloor k ∧ 1.95/sqrt (boundary (k+1)) ≤ 302.6/(logFloor k:ℝ)^4 := by
  have cert := error_check ⟨k-88,by omega⟩
  dsimp only at cert
  rw [show 88+(k-88)=k by omega] at cert
  refine ⟨cert.1,?_⟩
  apply (div_le_div_iff₀ (sqrt_pos.mpr (rpow_pos_of_pos (by norm_num) _))
    (pow_pos (Nat.cast_pos.mpr cert.1) 4)).mpr
  have certR : (1950:ℝ)*(logFloor k:ℝ)^4 ≤ 302600*(2:ℝ)^((k+1)/8:ℕ) := by exact_mod_cast cert.2
  have rt := mul_le_mul_of_nonneg_left (floor_root (k+1)) (by norm_num : (0:ℝ) ≤ 302600)
  change 1.95*(logFloor k:ℝ)^4 ≤ 302.6*sqrt (boundary (k+1))
  linarith only [certR,rt]

private theorem power_ratio (k m : ℕ) :
    (boundary k)^m/(boundary (k+1))^m = (2:ℝ)^(-(m:ℝ)/4) := by
  rw [← div_pow, boundary, boundary,←rpow_sub (by norm_num : (0:ℝ)<2),
    ←rpow_natCast, ←rpow_mul (by norm_num : (0:ℝ)≤2)]
  push_cast
  congr 1
  ring

private theorem integral_cap (k : ℕ) (strong : Bool) :
    (1-(boundary k)^(degree strong)/(boundary (k+1))^(degree strong))/(degree strong:ℝ) ≤
      (integralNumerator strong:ℝ)/1000 := by
  rw [power_ratio]
  cases strong
  · have sq : ((2:ℝ)^(-(1/2:ℝ)))^2 = 1/2 := by
      rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num [show -(1/2:ℝ)*((2:ℕ):ℝ) = -1 by norm_num, rpow_neg_one]
    have non : 0 ≤ (2:ℝ)^(-(1/2:ℝ)) := by positivity
    have low : (353/500:ℝ) ≤ (2:ℝ)^(-(1/2:ℝ)) := by
      apply (pow_le_pow_iff_left₀ (by norm_num) non (by decide : 2≠0)).mp
      rw [sq]
      norm_num
    norm_num [degree, integralNumerator]
    linarith only [low]
  · norm_num [degree,integralNumerator,rpow_neg_one]

private theorem degree_pos (strong : Bool) : 1 < degree strong := by cases strong <;> decide

theorem weight_nonneg_le (strong : Bool) {p : ℕ} (hp : p.Prime) :
    0 ≤ weight strong p ∧ weight strong p ≤ (p:ℝ)⁻¹ := by
  have sc : SievePointwise.score p ≤ CompletePrimes.score p :=
    (SievePointwise.score_le_iff_pow_le hp.pos).mpr ((score_iff hp.pos).mp le_rfl)
  have mul : -(degree strong:ℝ)/4*DeficitSupport.primeDeficit p ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      (sub_nonneg.mpr sc)
  unfold weight
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) (rpow_le_one_of_one_le_of_nonpos (by norm_num) mul)⟩

/-- The exact directed prime-moment coefficients used by the C++ deficit
model for analytic scores 89 through 248, including the first D9 row. -/
theorem weighted_mass (root : ExplicitPrimeEstimates.ThetaRoot) {k : ℕ}
    (lo : 88 ≤ k) (hi : k+1 ≤ 248) (strong : Bool) :
    (∑ p ∈ bucket (k+1), weight strong p) ≤ value (massWord k strong) := by
  let a := boundary k
  let b := boundary (k+1)
  let m := degree strong
  let F : ℝ := logFloor k
  have mpos : 1 < m := degree_pos strong
  have hab : a ≤ b := boundary_mono (Nat.le_succ k)
  have ha : 1427 ≤ a := by
    apply le_trans _ (boundary_mono lo)
    norm_num [boundary,show (88:ℝ)/4=(22:ℕ) by norm_num,rpow_natCast]
  have hb : b ≤ 10^19 := by
    apply (boundary_mono hi).trans
    norm_num [boundary,show (248:ℝ)/4=(62:ℕ) by norm_num,rpow_natCast]
  have ap : 0 < a := by linarith only [ha]
  have bp : 0 < b := ap.trans_le hab
  have score (p : ℕ) (hp : p∈bucket (k+1)) :=
    (in_bucket (Nat.succ_pos k)).mp hp
  have lower (p : ℕ) (hp : p∈bucket (k+1)) : F ≤ log (p:ℝ) := by
    have h : p∈block k (k+1) := by
      simpa only [bucket, if_neg (by omega : ¬ k+1≤40),
        block_eq_dyadic (by omega : 4<k)] using hp
    exact (cast_bound k).trans (log_le_log ap ((mem_block (by omega : 4<k) (Nat.le_succ k)).mp h).2.1)
  have moment := theta_moment root ha hab hb (k:=m-1) (by omega)
  have mm : m-1+1=m := by omega
  have mmR : ((m-1:ℕ):ℝ)+1 = (m:ℝ) := by exact_mod_cast mm
  rw [mm,mmR] at moment
  have bucketEq : bucket (k+1) = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [bucket,if_neg (by omega : ¬ k+1≤40),block_eq_dyadic (by omega : 4<k)]
    rfl
  rw [←bucketEq] at moment
  have err := error_le lo hi
  have fp : 0 < F := Nat.cast_pos.mpr err.1
  have normed : (∑ p ∈ bucket (k+1), weight strong p) =
      (∑ p ∈ bucket (k+1), (p:ℝ)^(m-1))/b^m := by
    rw [sum_div]
    apply sum_congr rfl
    intro p hp
    unfold weight
    have hm : 1 ≤ degree strong := (degree_pos strong).le
    rw [DeficitSupport.primeWeight_eq_power (score p hp).1.pos hm, (score p hp).2]
    congr 1
    unfold b boundary
    rw [←rpow_natCast, ←rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  have compar : ((∑ p ∈ bucket (k+1), (p:ℝ)^(m-1))*F) ≤
      ∑ p ∈ bucket (k+1), (p:ℝ)^(m-1)*log (p:ℝ) := by
    rw [sum_mul]
    exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (lower p hp) (by positivity))
  have scale : (((b^m-a^m)/(m:ℝ)+1.95*sqrt b*b^(m-1))/b^m) =
      (1-a^m/b^m)/(m:ℝ)+1.95/sqrt b := by
    have power : b^m=b^(m-1)*b := mm ▸ pow_succ b (m-1)
    have root : sqrt b * sqrt b = b := mul_self_sqrt bp.le
    have non : sqrt b ≠ 0 := (sqrt_pos.mpr bp).ne'
    conv_lhs => rw [add_div]
    have main : (b^m-a^m)/(m:ℝ)/b^m = (1-a^m/b^m)/(m:ℝ) := by field_simp
    rw [main]
    congr 1
    rw [power]
    field_simp [non,bp.ne']
    exact sq_sqrt bp.le
  have mass : (∑ p ∈ bucket (k+1), weight strong p) ≤
      ((integralNumerator strong:ℝ)/1000+302.6/F^4)/F := by
    rw [normed]
    apply (le_div_iff₀ fp).mpr
    rw [div_mul_eq_mul_div]
    calc
      _ ≤ (((b^m-a^m)/(m:ℝ)+1.95*sqrt b*b^(m-1))/b^m) :=
        div_le_div_of_nonneg_right (compar.trans moment) (by positivity)
      _ ≤ _ := scale.trans_le (add_le_add (integral_cap k strong) err.2)
  have qpos : (0:ℝ) < unit := by norm_num [unit]
  have main := coeff_up (integralNumerator strong*unit) (1000*logFloor k) (by omega : 0 < 1000*logFloor k)
  have errRound := coeff_up (3026*unit) (10*(logFloor k)^5) (Nat.mul_pos (by decide) (Nat.pow_pos err.1))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at main errRound
  apply mass.trans
  unfold value massWord
  rw [Nat.cast_add]
  apply (le_div_iff₀ qpos).mpr
  calc
    _ = ((integralNumerator strong:ℝ)*(unit:ℝ))/(1000*F) + 3026*(unit:ℝ)/(10*F^5) := by
      field_simp [fp.ne']
      ring
    _ ≤ _ := by
      simpa only [unit, Nat.cast_pow, Nat.cast_ofNat] using add_le_add main errRound

/-- Every deficit-weighted word at an analytic sieve stage is safe for
actual prime subsets, including both vectors at the first D9 cutoff. -/
theorem coefficient_sound (root : ExplicitPrimeEstimates.ThetaRoot) {k i : ℕ}
    (lo : 88 ≤ k) (hi : k+1 ≤ 248) (strong : Bool) (hiOrder : i ≤ 18) :
    AdaptiveSupport.totalWeight (weight strong) ((bucket (k+1)).powersetCard i) ≤
      value (weighted (packet (k+1)) (massWord k strong) i) := by
  apply weighted_sound (packet_sound root hi) _ _ (weighted_mass root lo hi strong) hiOrder
  intro p hp
  exact weight_nonneg_le strong ((in_bucket (Nat.succ_pos k)).mp hp).1

/-- Prefix-190 deficit bytes used for the actual first D9 marked bin. -/
theorem firstColumn_words :
    massWord 189 false = 1295564067046 ∧ massWord 189 true = 1102050020557 ∧
    weighted (packet 190) (massWord 189 false) 2 = 2981590534 ∧
    weighted (packet 190) (massWord 189 false) 4 = 5264 ∧
    weighted (packet 190) (massWord 189 true) 2 = 2157410691 ∧
    weighted (packet 190) (massWord 189 true) 4 = 2756 := by decide +kernel

end
end OppermannP2.AdaptiveMoments
