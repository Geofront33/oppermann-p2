import OppermannP2.Analytic.Volume
import LegendreP2.DusartReduction

namespace OppermannP2.ExplicitPrimeEstimates

open Finset Real MeasureTheory
open LegendreP2.DusartReduction LegendreP2.DyadicPrimeMass

noncomputable section

private def centered (x : ℝ) : ℝ := D x - g x * E x

private def integralRadius (L : ℝ) : ℝ :=
  151.3 / (4 * L^4) + 151.3 / (5 * L^5)

/-- Worst-case error in the centered reciprocal-prime difference, including
the contribution of the left endpoint. The argument is the natural logarithm. -/
def reciprocalRadius (L : ℝ) : ℝ := integralRadius L + 151.3 / L^5

private def majorant (t : ℝ) : ℝ := 151.3 * (1 + log t) / (t * log t^6)

private theorem radius_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => -integralRadius (log x)) (majorant t) t := by
  have tz : t ≠ 0 := by linarith
  have l := Real.hasDerivAt_log tz
  have lp := Real.log_pos ht
  have h₄ := (((l.pow 4).const_mul 4).inv (by positivity : (4:ℝ)*log t^4 ≠ 0)).const_mul 151.3
  have h₅ := (((l.pow 5).const_mul 5).inv (by positivity : (5:ℝ)*log t^5 ≠ 0)).const_mul 151.3
  dsimp only [integralRadius,div_eq_mul_inv]
  apply (h₄.add h₅).neg.congr_deriv
  unfold majorant
  simp only [Pi.pow_apply]
  field_simp [tz,lp.ne']; ring

private theorem kernel_continuous {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) :
    ContinuousOn kernel (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hb]
  intro t ht
  have t1 := ha.trans_le ht.1
  have t0 : 0 < t := by linarith
  have lt := log_pos t1
  unfold kernel
  fun_prop (disch := positivity)

private theorem endpoint_bound (h : Theta4) {x : ℝ} (hx : 2 ≤ x) :
    |g x * E x| ≤ 151.3 / log x^5 := by
  have x0 : 0 < x := by linarith
  have lx := log_pos (by linarith : 1 < x)
  have gp : 0 ≤ g x := by dsimp [g]; positivity
  rw [abs_mul, abs_of_nonneg gp]
  apply (mul_le_mul_of_nonneg_left (h x hx) gp).trans_eq
  unfold g
  field_simp

private theorem centered_bound (h : Theta4) {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    |centered b - centered a| ≤ integralRadius (log a) - integralRadius (log b) := by
  have ha' : 1 < a := by linarith
  have core := difference ha' hb
  have id : centered b - centered a = ∫ t in a..b, kernel t * E t := by
    dsimp [centered]
    linarith only [core]
  have th : IntervalIntegrable (fun t => kernel t * E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul
      (kernel_continuous ha' hb)
  have mc : ContinuousOn majorant (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hb]
    intro t ht
    have t1 := ha'.trans_le ht.1
    have t0 : 0 < t := by linarith
    have lt := log_pos t1
    unfold majorant
    fun_prop (disch := positivity)
  have im := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -integralRadius (log t))
    (f' := majorant) (a := a) (b := b)
    (fun t ht => radius_deriv (ha'.trans_le ((Set.uIcc_of_le hb) ▸ ht : t ∈ Set.Icc a b).1))
    mc.intervalIntegrable
  rw [id]
  calc
    _ ≤ ∫ t in a..b, |kernel t * E t| := intervalIntegral.abs_integral_le_integral_abs hb
    _ ≤ ∫ t in a..b, majorant t := by
      apply intervalIntegral.integral_mono_on hb th.abs mc.intervalIntegrable
      intro t ht
      have t1 := ha'.trans_le ht.1
      have t0 : 0 < t := by linarith
      have lt := log_pos t1
      have kp : 0 ≤ kernel t := by unfold kernel; positivity
      rw [abs_mul, abs_of_nonneg kp]
      apply (mul_le_mul_of_nonneg_left (h t (ha.trans ht.1)) kp).trans_eq
      unfold kernel majorant
      field_simp
    _ = _ := by linarith only [im]

/-- For two finite endpoints, the right-endpoint error fits within the
unused integral radius there, leaving only the radius at the left endpoint. -/
theorem reciprocal_difference (h : Theta4) {a b : ℝ} (ha : 2 ≤ a) (hl : 4 ≤ log a)
    (hb : a ≤ b) : |D b - D a| ≤ reciprocalRadius (log a) := by
  have log_bound : 4 ≤ log b := hl.trans (log_le_log (by linarith : 0 < a) hb)
  have hlog : 0 < log b := by linarith
  have hm : 151.3 / log b^5 ≤ integralRadius (log b) := by
    have hpow : 4 * log b^4 ≤ log b^5 := by
      calc
        4 * log b^4 ≤ log b * log b^4 := mul_le_mul_of_nonneg_right log_bound (pow_nonneg hlog.le 4)
        _ = log b^5 := by ring
    have h₁ : 151.3 / log b^5 ≤ 151.3 / (4 * log b^4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    unfold integralRadius
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  calc
    _ = |centered b - centered a + (g b * E b - g a * E a)| := by
      unfold centered
      ring_nf
    _ ≤ |centered b - centered a| + (|g b * E b| + |g a * E a|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ _ := by
      unfold reciprocalRadius
      linarith only [centered_bound h ha hb, endpoint_bound h ha, endpoint_bound h (ha.trans hb), hm]

theorem reciprocalRadius_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    reciprocalRadius b ≤ reciprocalRadius a := by
  unfold reciprocalRadius integralRadius
  have p4 := pow_le_pow_left₀ ha.le hab 4
  have p5 := pow_le_pow_left₀ ha.le hab 5
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 151.3)
    (by positivity : 0 < 4 * a^4) (mul_le_mul_of_nonneg_left p4 (by norm_num : (0:ℝ) ≤ 4))
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 151.3)
    (by positivity : 0 < 5 * a^5) (mul_le_mul_of_nonneg_left p5 (by norm_num : (0:ℝ) ≤ 5))
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 151.3) (by positivity : 0 < a^5) p5
  exact add_le_add (add_le_add h₁ h₂) h₃


private theorem radius_le_inverse_cube {L₀ L c : ℝ} (h₀ : 0 < L₀) (hL : L₀ ≤ L)
    (hc : 151.3/(4*L₀) + 151.3/(5*L₀^2) + 151.3/L₀^2 ≤ c) :
    reciprocalRadius L ≤ c / L^3 := by
  have h0 := h₀.trans_le hL
  have h2 := pow_le_pow_left₀ h₀.le hL 2
  have a : (151.3:ℝ)/(4*L) ≤ 151.3/(4*L₀) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  have b : (151.3:ℝ)/(5*L^2) ≤ 151.3/(5*L₀^2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have c' : (151.3:ℝ)/L^2 ≤ 151.3/L₀^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  calc
    reciprocalRadius L = (151.3/(4*L) + 151.3/(5*L^2) + 151.3/L^2)/L^3 := by
      unfold reciprocalRadius integralRadius
      field_simp [h0.ne']
    _ ≤ c/L^3 := div_le_div_of_nonneg_right ((add_le_add (add_le_add a b) c').trans hc) (by positivity)

open Filter Topology

/-- The quartic Chebyshev estimate suffices for Dusart's tolerance at every
endpoint with natural logarithm at least 194, with the canonical constant. -/
theorem canonical_reciprocal_bound (h : Theta4) :
    Tendsto D atTop (𝓝 mertens) ∧
      ∀ x : ℝ, 194 ≤ log x → 2 ≤ x → |D x - mertens| ≤ tolerance x := by
  let S : Set ℝ := {u | ∃ t : ℝ, 2 ≤ t ∧ u = centered t - integralRadius (log t)}
  have nz : S.Nonempty := ⟨_, 2, le_rfl, rfl⟩
  have rad (t : ℝ) (ht : 2 ≤ t) : 0 ≤ integralRadius (log t) := by
    have lp := log_pos (by linarith : 1 < t)
    unfold integralRadius
    positivity
  have cross (t x : ℝ) (ht : 2 ≤ t) (hx : 2 ≤ x) :
      centered t - integralRadius (log t) ≤ centered x + integralRadius (log x) := by
    rcases le_total t x with hle | hle
    · have d := (abs_le.mp (centered_bound h ht hle)).1
      linarith only [d, rad x hx]
    · have d := (abs_le.mp (centered_bound h hx hle)).2
      linarith only [d, rad t ht]
  have bound (x : ℝ) (hx : 2 ≤ x) : ∀ u ∈ S, u ≤ centered x + integralRadius (log x) := by
    rintro _ ⟨t, ht, rfl⟩
    exact cross t x ht hx
  have error (x : ℝ) (hl : 194 ≤ log x) (hx : 2 ≤ x) : |D x - sSup S| ≤ tolerance x := by
    have low := le_csSup (show BddAbove S from ⟨_, bound _ hx⟩)
      (show centered x - integralRadius (log x) ∈ S from ⟨x,hx,rfl⟩)
    have up := csSup_le nz (bound _ hx)
    have delta : |centered x - sSup S| ≤ integralRadius (log x) := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ = |(centered x - sSup S) + g x * E x| := by unfold centered; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ reciprocalRadius (log x) := add_le_add delta (endpoint_bound h hx)
      _ ≤ _ := radius_le_inverse_cube (L₀ := 194) (by norm_num) hl (by norm_num)
  have converges : Tendsto D atTop (𝓝 (sSup S)) := by
    have power := (tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)).comp Real.tendsto_log_atTop
    have shrinking : Tendsto tolerance atTop (𝓝 0) := power.const_div_atTop (1/5:ℝ)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ shrinking
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 194, eventually_ge_atTop (2:ℝ)] with x hl hx
    simpa only [Real.dist_eq] using error x hl hx
  have constant : mertens = sSup S := converges.limUnder_eq
  rw [constant]
  exact ⟨converges, error⟩


open LegendreP2 LegendreP2.BlockSieve

private abbrev A : ℝ := ((2^22:ℕ):ℝ)
private abbrev baseBound : ℝ := 42447883614880862/(2:ℝ)^60
private abbrev volumeSlack : ℝ := (0.000921:ℝ)

private theorem lower_log : 15.2482 ≤ log A := by
  rw [show A = (2:ℝ)^22 by norm_num, Real.log_pow]
  linarith only [Real.log_two_gt_d9]

private theorem negative_log_volume (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    -log (V R) = (∑ p ∈ R, (p:ℝ)⁻¹) + ∑ p ∈ R, MertensProduct.extra p := by
  unfold V
  rw [log_prod (fun p hp => (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast (hR p hp).one_lt))).ne'), ←sum_neg_distrib, ←sum_add_distrib]
  exact sum_congr rfl fun p _ => by unfold MertensProduct.extra; ring

private theorem tail_volume (h : Theta4) {z : ℝ} (hz : A ≤ z) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ 2^22 < p ∧ (p:ℝ) ≤ z) :
    log A * exp (-volumeSlack) ≤ V R * log z := by
  have la : 0 < log A := (show (0:ℝ) < 15.2482 by norm_num).trans_le lower_log
  have lz := la.trans_le (log_le_log (by norm_num : (0:ℝ) < A) hz)
  have prime (p : ℕ) (hp : p ∈ R) := (hR p hp).1
  have pos := V_pos prime
  have hfloor : 2^22 ≤ ⌊z⌋₊ := Nat.le_floor hz
  have sub : R ⊆ (Ioc (2^22) ⌊z⌋₊).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hR p hp).2.1, Nat.le_floor (hR p hp).2.2⟩, prime p hp⟩
  have recip := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
    sub (fun _ _ _ => by positivity)
  rw [PrimeMass.bin_eq hfloor] at recip
  have est := (abs_le.mp (reciprocal_difference h (by norm_num : (2:ℝ) ≤ A)
    ((by norm_num : (4:ℝ) ≤ 15.2482).trans lower_log) hz)).2
  unfold D at est
  rw [Nat.floor_natCast] at est
  have rad := reciprocalRadius_antitone (by norm_num : (0:ℝ) < 15.2482) lower_log
  have small : reciprocalRadius (log A) + 1/A ≤ volumeSlack :=
    (add_le_add rad (le_refl (1/A))).trans (by norm_num [reciprocalRadius, integralRadius])
  have err := MertensProduct.extra_tail R (N:=2^22) (by decide)
    (fun p hp => ⟨prime p hp, (hR p hp).2.1⟩)
  have logbound : -volumeSlack ≤ log (V R * log z / log A) := by
    rw [log_div (mul_ne_zero pos.ne' lz.ne') la.ne', log_mul pos.ne' lz.ne']
    simp only [one_div] at recip small
    change _ ≤ A⁻¹ at err
    have sol := (add_le_add recip err : (∑ p ∈ R, (p:ℝ)⁻¹) + ∑ p ∈ R, MertensProduct.extra p ≤ _)
    rw [← negative_log_volume R prime] at sol
    have est' : Cutpoints.cumulative ⌊z⌋₊ - Cutpoints.cumulative (2^22) ≤
        log (log z) - log (log A) + reciprocalRadius (log A) := by
      linarith only [est]
    have mid := sol.trans (add_le_add est' (le_refl A⁻¹))
    have mid' : -log (V R) ≤ log (log z) - log (log A) + volumeSlack := by
      refine mid.trans ?_
      rw [add_assoc]
      exact add_le_add (le_refl _) small
    linarith only [mid']
  have hexp := exp_le_exp.mpr logbound
  rw [exp_log (div_pos (mul_pos pos lz) la)] at hexp
  simpa only [mul_comm] using (le_div_iff₀ la).mp hexp

/-- A single quartic Chebyshev premise suffices for the density of any finite
subset of primes up to the cutoff. The open product is included. -/
theorem density_set (h : Theta4) {z : ℝ} (hz : (2:ℝ)^22 ≤ z) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) : (14/25:ℝ) < V P * log z := by
  let B := Volume.sievePrimes A
  let R := P \ B
  have a : A ≤ z := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
  have la := lt_of_lt_of_le (by norm_num : (0:ℝ) < 15.2482) lower_log
  have lz := la.trans_le (log_le_log (by norm_num : (0:ℝ) < A) a)
  have pr (p : ℕ) (hr : p ∈ R) : p.Prime ∧ 2^22 < p ∧ (p:ℝ) ≤ z := by
    obtain ⟨pi, pb⟩ := mem_sdiff.mp hr
    have pp := (hp p pi).1
    have big : ¬ p < 2^22 := fun hlt => pb
      (Volume.mem_sievePrimes.mpr ⟨pp, by exact_mod_cast hlt⟩)
    have hne : p ≠ 2^22 := by
      intro eq
      rw [eq] at pp
      exact (by norm_num : ¬ Nat.Prime (2^22)) pp
    exact ⟨pp, lt_of_le_of_ne (le_of_not_gt big) hne.symm, (hp p pi).2⟩
  have lower := tail_volume h a R pr
  have vR := V_pos (B:=R) fun p hr => (pr p hr).1
  have vb : baseBound ≤ V B := by
    unfold baseBound
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2^60)).mpr
    rw [mul_comm]
    change _ ≤ _ * Volume.sieveVolume A
    rw [show A = (2:ℝ)^22 by norm_num]
    exact Volume.base_product
  have memB : B ∪ R = B ∪ P := union_sdiff_self_eq_union
  have join : V (B ∪ R) = V B * V R := prod_union disjoint_sdiff
  have drop : V (B ∪ R) ≤ V P := by
    rw [memB]
    apply prod_le_prod_of_subset_of_le_one₀ subset_union_right
    · intro p hp'
      have pr : p.Prime := (mem_union.mp hp').elim
        (fun hB => (Volume.mem_sievePrimes.mp hB).1) (fun hP => (hp p hP).1)
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast pr.one_lt : (1:ℝ) < p))).le
    · intro p _ _
      exact sub_le_self _ (by positivity)
  rw [join] at drop
  have domain : baseBound * (log A * exp (-volumeSlack)) ≤ V P * log z := calc
    _ ≤ baseBound * (V R * log z) := mul_le_mul_of_nonneg_left lower (by norm_num)
    _ ≤ V B * (V R * log z) := mul_le_mul_of_nonneg_right vb (mul_nonneg vR.le lz.le)
    _ = (V B * V R) * log z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right drop lz.le
  have ex : 0.999079 ≤ exp (-volumeSlack) := by
    convert Real.add_one_le_exp (-volumeSlack) using 1
    norm_num
  have cq := mul_le_mul_of_nonneg_left (mul_le_mul lower_log ex (by norm_num) la.le)
    (by norm_num : 0 ≤ baseBound)
  exact (by norm_num [baseBound] : (14/25:ℝ) < baseBound * (15.2482 * 0.999079)).trans_le (cq.trans domain)

theorem density (h : Theta4) {z : ℝ} (hz : (2:ℝ)^22 ≤ z) :
    (14/25:ℝ) < Volume.sieveVolume z * log z :=
  density_set h hz _ (fun _ hp => ⟨(Volume.mem_sievePrimes.mp hp).1, (Volume.mem_sievePrimes.mp hp).2.le⟩)

/-- The half-interval normalization uses only the quartic Chebyshev bound. -/
theorem half_normalization (h : Theta4) {n Z : ℕ} (hn : 1999 ≤ n) (hZ : 88 ≤ Z) :
    let z := (2:ℝ)^((Z:ℝ)/4)
    Real.sqrt ((n^2 + 2*n : ℕ) : ℝ) ≤
      (31:ℝ)/50 * Z * (halfRadius n * Volume.sieveVolume z) := by
  dsimp only
  let z := (2:ℝ)^((Z:ℝ)/4)
  have hz : (2:ℝ)^22 ≤ z := by
    dsimp [z]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hZ' : (88:ℝ) ≤ Z := by exact_mod_cast hZ
    push_cast
    linarith
  exact SievePointwise.halfTent_normalization hn (Volume.sieveVolume_pos z).le (density h hz).le

/-- Large heights need only this weaker density normalization. -/
theorem tail_density (h : Theta4) {L : ℝ} (hL : 2490 ≤ L) :
    4 / L < Volume.sieveVolume (exp ((31/250:ℝ) * L)) := by
  have hz : (2:ℝ)^22 ≤ exp ((31/250:ℝ) * L) := by
    rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2^22), Real.log_pow]
    linarith only [Real.log_two_lt_d9, hL]
  have hdensity := density h hz
  rw [Real.log_exp] at hdensity
  apply (div_lt_iff₀ (by linarith : 0 < L)).mpr
  nlinarith only [hdensity]


private theorem mass_inclusive {a b : ℝ} {N : ℕ} (P : Finset ℕ) (hab : a ≤ b) (hN : 0 < N)
    (hNa : (N:ℝ) ≤ a) (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ + (N:ℝ)⁻¹ := by
  let S := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have sub : P ⊆ insert ⌊a⌋₊ S := by
    intro p h
    obtain ⟨hpp, hl, hu⟩ := hp p h
    by_cases he : p = ⌊a⌋₊
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_ne (Nat.floor_le_of_le hl) (Ne.symm he), Nat.le_floor hu⟩, hpp⟩)
  have hi : ⌊a⌋₊ ∉ S := by simp [S]
  have h := sum_le_sum_of_subset_of_nonneg sub (f:=fun p : ℕ => (p:ℝ)⁻¹) (by intros; positivity)
  rw [sum_insert hi] at h
  have he := PrimeMass.bin_eq (Nat.floor_mono hab)
  simp only [one_div] at he
  change (∑ p ∈ S, (p:ℝ)⁻¹) = _ at he
  rw [he, add_comm] at h
  have d : (N:ℝ) ≤ (⌊a⌋₊:ℝ) := by exact_mod_cast Nat.le_floor hNa
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  exact h.trans (add_le_add le_rfl (inv_anti₀ n0 d))

/-- The inclusive prime-bin estimate also follows from the quartic Chebyshev
bound, including an allowance for a prime at the left endpoint. -/
theorem prime_bin (h : Theta4) {L i j : ℝ} (P : Finset ℕ) (hL : 0 < L)
    (hi : 0 < i) (hij : i ≤ j) (ht : 100 ≤ i*L)
    (hp : ∀ p ∈ P, p.Prime ∧ exp (i*L) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (j*L)) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ (j-i)/i + 5/(i*L)^3 := by
  let t := i*L
  let u := j*L
  have tpos : 0 < t := mul_pos hi hL
  have tu : t ≤ u := mul_le_mul_of_nonneg_right hij hL.le
  have hu : 0 < u := tpos.trans_le tu
  have et : 2 ≤ exp t := by linarith only [add_one_le_exp t, ht]
  let N := ⌈t^3⌉₊
  have hpow : (1:ℝ) ≤ t^3 := one_le_pow₀ (by linarith only [ht])
  have hN : 0 < N := Nat.ceil_pos.mpr (pow_pos tpos 3)
  have t4 := Real.pow_div_factorial_le_exp t tpos.le 4
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.reduceMul, Nat.cast_ofNat] at t4
  have Nle : (N:ℝ) ≤ exp t := by
    have ceil := Nat.ceil_lt_add_one (pow_nonneg tpos.le 3)
    change (N:ℝ) < t^3+1 at ceil
    have tt : 100 ≤ t := ht
    nlinarith only [t4, ceil, hpow, mul_nonneg (sub_nonneg.mpr tt) (pow_nonneg tpos.le 3)]
  have mass := mass_inclusive P (exp_le_exp.mpr tu) hN Nle hp
  have el : 4 ≤ log (exp t) := by rw [log_exp]; linarith only [ht]
  have est := (abs_le.mp (reciprocal_difference h et el (exp_le_exp.mpr tu))).2
  simp only [D,log_exp] at est
  have lower := inv_anti₀ (pow_pos tpos 3) (Nat.le_ceil (t^3))
  change (N:ℝ)⁻¹ ≤ (t^3)⁻¹ at lower
  have ratio' : u/t = j/i := by dsimp [u,t]; field_simp
  have logq := Real.log_le_sub_one_of_pos (div_pos hu tpos)
  rw [log_div hu.ne' tpos.ne', ratio'] at logq
  have id : j/i - 1 = (j-i)/i := by field_simp
  rw [id] at logq
  have rat := radius_le_inverse_cube (L₀ := 100) (L := t) (c := 1) (by norm_num) ht (by norm_num)
  have inv_eq : (t^3)⁻¹ = 1/t^3 := (one_div _).symm
  rw [inv_eq] at lower
  have est' : Cutpoints.cumulative ⌊exp u⌋₊ - Cutpoints.cumulative ⌊exp t⌋₊ ≤
      log u - log t + reciprocalRadius t := by linarith only [est]
  calc
    _ ≤ (log u - log t + reciprocalRadius t) + (N:ℝ)⁻¹ := mass.trans (add_le_add est' le_rfl)
    _ ≤ (j-i)/i + 1/t^3 + 1/t^3 := add_le_add (add_le_add logq rat) lower
    _ = (j-i)/i + 2/t^3 := by ring
    _ ≤ (j-i)/i + 5/(i*L)^3 := add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))


/-- The finite-height inequalities used here from Büthe's Theorem 2,
with the corrected real lower endpoint 1427. -/
def ThetaRoot : Prop := ∀ t : ℝ, 1427 ≤ t → t ≤ 10^19 →
  -(1.95 * sqrt t) ≤ E t ∧ E t ≤ 0

theorem root_difference_upper_of_local {a b k s : ℝ} (ha : 1 < a)
    (hab : a ≤ b) (hk : 0 < k) (hka : k ≤ log a)
    (hs : 0 < s) (hsa : s ≤ sqrt a)
    (h : ∀ t ∈ Set.Icc a b, -(1.95*sqrt t) ≤ E t ∧ E t ≤ 0) :
    D b - D a ≤ 2/(k*s) := by
  have a1 : 1 < a := ha
  have a0 : 0 < a := by linarith
  have la := log_pos a1
  have sa := sqrt_pos_of_pos a0
  have gp : 0 ≤ g a := by unfold g; positivity
  have gb : 0 ≤ g b := by
    have b0 := a0.trans_le hab
    have lb := log_pos (a1.trans_le hab)
    unfold g
    positivity
  have eb := mul_nonpos_of_nonneg_of_nonpos gb (h b ⟨hab,le_rfl⟩).2
  have ei : (∫ t in a..b, kernel t * E t) ≤ 0 := by
    have zg : 0 ≤ ∫ t in a..b, -(kernel t * E t) := by
      apply intervalIntegral.integral_nonneg hab
      intro t ht
      have t0 := a0.trans_le ht.1
      have lt := log_pos (a1.trans_le ht.1)
      have kp : 0 ≤ kernel t := by unfold kernel; positivity
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos kp (h t ht).2)
    rwa [intervalIntegral.integral_neg, neg_nonneg] at zg
  have budget : g a * (-E a) ≤ 2 / (k*s) := calc
    _ ≤ g a * (2*sqrt a) := by
      apply mul_le_mul_of_nonneg_left _ gp
      linarith only [(h a ⟨le_rfl,hab⟩).1, sqrt_nonneg a]
    _ = 2 / (log a * sqrt a) := by
      unfold g
      field_simp [a0.ne', la.ne', sa.ne']
      nlinarith only [sq_sqrt a0.le]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos hk hs)
      (mul_le_mul hka hsa hs.le la.le)
  linarith only [difference a1 hab, eb, ei, budget]

private theorem root_difference_upper (h : ThetaRoot) {a b k s : ℝ} (ha : 1427 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 10^19) (hk : 0 < k) (hka : k ≤ log a)
    (hs : 0 < s) (hsa : s ≤ sqrt a) :
    D b - D a ≤ 2/(k*s) :=
  root_difference_upper_of_local (by linarith) hab hk hka hs hsa
    (fun t ht => h t (ha.trans ht.1) (ht.2.trans hb))

private abbrev transition : ℝ := (2:ℝ)^56

private theorem transition_log : 38.81 ≤ log transition := by
  rw [show transition = (2:ℝ)^56 by rfl, Real.log_pow]
  linarith only [Real.log_two_gt_d9]

/-- Use the finite-height sign up to the transition and the quartic bound
above it. The error is one-sided, as required by the product inequality. -/
theorem mixed_difference_upper (h : Theta4) (root : ThetaRoot) {a b k s : ℝ}
    (ha : 1427 ≤ a) (hab : a ≤ b) (hk : 0 < k) (hka : k ≤ log a)
    (hs : 0 < s) (hsa : s ≤ sqrt a) :
    D b - D a ≤ 2/(k*s) + 0.00001874 := by
  have r : reciprocalRadius (log transition) ≤ 0.00001874 :=
    (reciprocalRadius_antitone (by norm_num) transition_log).trans
      (by norm_num [reciprocalRadius, integralRadius])
  have ct : 2 ≤ transition := by norm_num
  have cl : 4 ≤ log transition := (by norm_num : (4:ℝ) ≤ 38.81).trans transition_log
  rcases le_total a transition with hac | hca
  · rcases le_total b transition with hbc | hcb
    · have lo := root_difference_upper root ha hab (hbc.trans (by norm_num)) hk hka hs hsa
      linarith only [lo]
    · have lo := root_difference_upper root ha hac (by norm_num) hk hka hs hsa
      have hi := (abs_le.mp (reciprocal_difference h ct cl hcb)).2.trans r
      linarith only [lo, hi]
  · have ca := log_le_log (by norm_num : 0 < transition) hca
    have ra := reciprocalRadius_antitone ((by norm_num : (0:ℝ) < 4).trans_le cl) ca
    have hi := (abs_le.mp (reciprocal_difference h (ct.trans hca) (cl.trans ca) hab)).2.trans (ra.trans r)
    linarith only [hi, div_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_pos hk hs).le]

/-- Convert a one-sided reciprocal-prime error into an inclusive prime
product ratio, with a separate allowance for an included left endpoint. -/
theorem product_ratio_of_difference {a b eps error : ℝ} {N : ℕ} (P : Finset ℕ)
    (ha : 1 < a) (hab : a ≤ b) (hN : 0 < N) (hNa : (N:ℝ) < a)
    (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b)
    (heps : 0 ≤ eps) (hD : D b - D a ≤ error) (hbudget : error + 2*(N:ℝ)⁻¹ ≤ log (1+eps)) :
    (V P)⁻¹ ≤ (1+eps)*log b/log a := by
  have a0 : 0 < a := by linarith
  have ap := log_pos ha
  have bp := log_pos (ha.trans_le hab)
  have ep : 0 < 1+eps := by linarith
  have mass := mass_inclusive P hab hN hNa.le hp
  have prime (p : ℕ) (h : p ∈ P) := (hp p h).1
  have extra := MertensProduct.extra_tail P hN (fun p h =>
    ⟨prime p h, by exact_mod_cast hNa.trans_le (hp p h).2.1⟩)
  have pos := V_pos prime
  apply (log_le_log_iff (inv_pos.mpr pos) (div_pos (mul_pos ep bp) ap)).mp
  rw [log_inv, negative_log_volume P prime, log_div (mul_ne_zero ep.ne' bp.ne') ap.ne', log_mul ep.ne' bp.ne']
  unfold D at hD
  linear_combination mass + extra + hD + hbudget

/-- The stronger short-sieve product ratio with logarithmic cutoff 130
follows from the quartic Chebyshev bound alone. -/
theorem ratio_130 (h : Theta4) {a b : ℝ} (P : Finset ℕ) (ha : exp 130 ≤ a) (hab : a ≤ b)
    (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (V P)⁻¹ ≤ 1.000001 * log b/log a := by
  have hlo : ((10000000:ℕ):ℝ) < a := by
    have t := Real.pow_div_factorial_le_exp (130:ℝ) (by norm_num) 5
    norm_num [Nat.factorial_succ] at t
    norm_num
    linarith only [ha,t]
  have l : 130 ≤ log a := (le_log_iff_exp_le (by norm_num at hlo; linarith only [hlo])).mpr ha
  have a2 : 2 ≤ a := by norm_num at hlo; linarith only [hlo]
  have err := (abs_le.mp (reciprocal_difference h a2 ((by norm_num : (4:ℝ) ≤ 130).trans l) hab)).2.trans
    (reciprocalRadius_antitone (by norm_num) l)
  have eqn : (1:ℝ)+0.000001 = 1.000001 := by norm_num
  rw [← eqn]
  refine product_ratio_of_difference P (by linarith only [a2]) hab (by decide) hlo hp (by norm_num) err ?_
  exact (by norm_num [reciprocalRadius, integralRadius] : _ ≤ 2*(0.000001:ℝ)/(0.000001+2)).trans
    (Real.le_log_one_add_of_nonneg (by norm_num))


/-- The BJS product ratio at the pre-sieve cutoff, derived from Chebyshev
function bounds alone. -/
theorem bjs_ratio (h : Theta4) (root : ThetaRoot) {a b : ℝ} (P : Finset ℕ)
    (ha : exp 15 ≤ a) (hab : a ≤ b)
    (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (V P)⁻¹ ≤ 1.0001 * log b/log a := by
  have exp_lower : (1800:ℝ)^2 < exp 15 := calc
    _ < (2.7182818283:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have alower := exp_lower.trans_le ha
  have a0 : 0 < a := by linarith only [alower]
  have a1 : 1 < a := by linarith only [alower]
  have a14 : 1427 ≤ a := by linarith only [alower]
  have aN : ((3000000:ℕ):ℝ) < a := by norm_num; linarith only [alower]
  have alog := (le_log_iff_exp_le a0).mpr ha
  have sa : 1800 ≤ sqrt a := (le_sqrt (by norm_num) a0.le).mpr alower.le
  have err := mixed_difference_upper h root a14 hab (by norm_num : (0:ℝ) < 15)
    alog (by norm_num) sa
  rw [show (1.0001:ℝ) = 1 + 0.0001 by norm_num]
  refine product_ratio_of_difference P a1 hab (by decide) aN hp (by norm_num) err ?_
  exact (by norm_num : _ ≤ 2*(0.0001:ℝ)/(0.0001+2)).trans
    (Real.le_log_one_add_of_nonneg (by norm_num))

/-- The reciprocal Euler-product hypothesis used by the nested sieve
at its actual first possible prime cutoff. -/
def BJSProductRatio : Prop :=
  ∀ (P : Finset ℕ) {a b : ℝ}, exp 15 ≤ a → a ≤ b →
    (∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) →
    (V P)⁻¹ ≤ 1.0001 * log b/log a

theorem bjsProductRatio_of_root (h : Theta4) (root : ThetaRoot) : BJSProductRatio :=
  fun P {_ _} ha hab hp => bjs_ratio h root P ha hab hp

/-- A common constant for the BJS dimension-one product condition. -/
theorem bjs_uniform (h : Theta4) (root : ThetaRoot) :
    ∃ K : ℝ, 1 < K ∧ K < 1 + 0.00012 ∧ ∀ (P : Finset ℕ) (a b : ℝ), 1 < a → a < b →
      (∀ p ∈ P, p.Prime ∧ exp 15 ≤ (p:ℝ) ∧ a ≤ (p:ℝ) ∧ (p:ℝ) < b) →
      (V P)⁻¹ ≤ K * log b/log a := by
  refine ⟨1.0001, by norm_num, by norm_num, ?_⟩
  intro P a b ha hab hp
  have ap := log_pos ha
  have bp := log_pos (ha.trans hab)
  by_cases hb : exp 15 ≤ b
  · have main := bjs_ratio h root P (a:=max a (exp 15)) (le_max_right ..) (max_le hab.le hb)
      (fun p hp' => ⟨(hp p hp').1, max_le (hp p hp').2.2.1 (hp p hp').2.1, (hp p hp').2.2.2.le⟩)
    exact main.trans (div_le_div_of_nonneg_left (by positivity) ap
      (log_le_log (by linarith) (le_max_left ..)))
  · have emp : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp' =>
      hb ((hp p hp').2.1.trans (hp p hp').2.2.2.le))
    rw [emp, V, prod_empty, inv_one, le_div_iff₀ ap, one_mul]
    have ratio := log_lt_log (by linarith) hab
    linarith only [ratio, bp]

/-- The physical-pair ratio with the actual open prime cutoffs. -/
theorem quarter_product_ratio (h : Theta4) (root : ThetaRoot) {Z v : ℕ}
    (large : 160 ≤ Z) (range : Z ≤ v) :
    let a := boundary Z
    let b := boundary v
    (Z:ℝ)/v * (27^4/(27^4+11):ℝ) ≤ Volume.sieveVolume b / Volume.sieveVolume a := by
  dsimp only
  let a := boundary Z
  let b := boundary v
  let ε : ℝ := 11/27^4
  let N : ℕ := 2^40 - 1
  let R := Volume.sievePrimes b \ Volume.sievePrimes a
  have largeR : (160:ℝ) ≤ Z := by exact_mod_cast large
  have zp : (0:ℝ) < Z := by linarith
  have vp : (0:ℝ) < v := zp.trans_le (by exact_mod_cast range)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast range) (by norm_num))
  have ha : (2:ℝ)^40 ≤ a := by
    dsimp [a, boundary]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have alog : (27:ℝ) ≤ log a := by
    rw [show log a = (Z:ℝ)/4 * log 2 from boundary_log _]
    have bound := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
      (show (0:ℝ) ≤ (Z:ℝ)/4 by positivity)
    nlinarith only [bound, largeR]
  have a0 : 0 ≤ a := (by norm_num : (0:ℝ) ≤ (2:ℝ)^40).trans ha
  have a1 : 1 < a := (by norm_num : (1:ℝ) < (2:ℝ)^40).trans_le ha
  have a14 : 1427 ≤ a := (by norm_num : (1427:ℝ) ≤ (2:ℝ)^40).trans ha
  have sa : (2:ℝ)^20 ≤ sqrt a := (le_sqrt (by norm_num) a0).mpr
    ((by norm_num : ((2:ℝ)^20)^2 ≤ (2:ℝ)^40).trans ha)
  have cut : (N:ℝ) < a := (by norm_num [N] : (N:ℝ) < (2:ℝ)^40).trans_le ha
  have mem (p : ℕ) (hp : p ∈ R) : p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b := by
    obtain ⟨pb, pa⟩ := mem_sdiff.mp hp
    have data := Volume.mem_sievePrimes.mp pb
    exact ⟨data.1, le_of_not_gt (fun hlt => pa (Volume.mem_sievePrimes.mpr ⟨data.1,hlt⟩)), data.2.le⟩
  have err := mixed_difference_upper h root a14 hab (by norm_num : (0:ℝ) < 27) alog (by norm_num) sa
  have budget : 2/(27*(2:ℝ)^20) + 0.00001874 + 2*(N:ℝ)⁻¹ ≤ log (1+ε) :=
    (by norm_num [ε, N] : _ ≤ 2*ε/(ε+2)).trans (Real.le_log_one_add_of_nonneg (by norm_num [ε]))
  have ratio := product_ratio_of_difference R a1 hab (by decide +kernel) cut mem
    (by norm_num [ε]) err budget
  have logarithm : log b / log a = (v:ℝ) / Z := by
    rw [show log b = (v:ℝ)/4*log 2 from boundary_log _,
        show log a = (Z:ℝ)/4*log 2 from boundary_log _]
    field_simp [zp.ne', (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  let U := (1+ε)*((v:ℝ)/Z)
  have inv : (V R)⁻¹ ≤ U := ratio.trans_eq (by dsimp [U]; rw [← logarithm]; ring)
  have vr : 0 < V R := V_pos (fun p hp => (mem p hp).1)
  have sub : Volume.sievePrimes a ⊆ Volume.sievePrimes b := by
    intro p hp
    obtain ⟨hprime, hlt⟩ := Volume.mem_sievePrimes.mp hp
    exact Volume.mem_sievePrimes.mpr ⟨hprime, hlt.trans_le hab⟩
  have union : Volume.sievePrimes a ∪ R = Volume.sievePrimes b :=
    union_sdiff_self_eq_union.trans (union_eq_right.mpr sub)
  have prod_split : Volume.sieveVolume b = Volume.sieveVolume a * V R := by
    unfold Volume.sieveVolume
    rw [← union]
    exact prod_union disjoint_sdiff
  change _ ≤ Volume.sieveVolume b / Volume.sieveVolume a
  rw [show Volume.sieveVolume b / Volume.sieveVolume a = V R by
    rw [prod_split]
    field_simp [(Volume.sieveVolume_pos a).ne']]
  have upos : 0 < U := by dsimp [U, ε]; positivity
  refine le_of_mul_le_mul_right ?_ upos
  have exact_recip : ((Z:ℝ)/v*(27^4/(27^4+11):ℝ))*U = 1 := by
    dsimp [U, ε]
    field_simp [zp.ne', vp.ne']
  rw [exact_recip, mul_comm]
  simpa only [inv_mul_cancel₀ vr.ne'] using mul_le_mul_of_nonneg_right inv vr.le


private theorem quarter_sqrt_growth {u : ℕ} (hu : 88 ≤ u) :
    2048*((u:ℝ)/88)^2 ≤ sqrt (boundary u) := by
  have hr : (88:ℝ) ≤ u := by exact_mod_cast hu
  let s : ℝ := ((u:ℝ)-88)*log 2/16
  have s₁ : ((u:ℝ)-88)/88 ≤ s := by
    have logbase : (1:ℝ)/88 ≤ log 2/16 := by linarith only [Real.log_two_gt_d9]
    calc
      _ = ((u:ℝ)-88)*(1/88) := by ring
      _ ≤ ((u:ℝ)-88)*(log 2/16) := mul_le_mul_of_nonneg_left logbase (sub_nonneg.mpr hr)
      _ = s := by dsimp [s]; ring
  have e : (u:ℝ)/88 ≤ exp s := by linarith only [s₁, add_one_le_exp s]
  have p := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (u:ℝ)/88) e 2
  have eqn : sqrt (boundary u) = 2048*(exp s)^2 := by
    rw [sqrt_eq_rpow, boundary, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← exp_nat_mul]
    have p₁ : ((u:ℝ)/4)*(1/2) = 11 + ((u:ℝ)-88)/8 := by ring
    rw [p₁, rpow_add (by norm_num : (0:ℝ) < 2)]
    have p₂ : (2:ℝ)^(11:ℝ) = 2048 := by rw [show (11:ℝ) = ((11:ℕ):ℝ) by norm_num, rpow_natCast]; norm_num
    rw [p₂, rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [show log 2 * (((u:ℝ)-88)/8) = (↑(2:ℕ):ℝ)*s by dsimp [s]; ring]
  rw [eqn]
  exact mul_le_mul_of_nonneg_left p (by norm_num)

/-- The wide D3 reciprocal mass estimate for each individual quarter-bit
cell. Büthe's finite-range sign handles the low scores, and the original
short-block quartic estimate handles all higher scores. -/
theorem quarter_reciprocal_upper (h : Theta4) (root : ThetaRoot) {u : ℕ} (hu : 88 ≤ u) :
    (∑ p ∈ block u (u+1), 1/(p:ℝ)) ≤
      1/(u:ℝ) - 1/(2*(u:ℝ)^2) + 79/(u:ℝ)^3 := by
  let a := boundary u
  let b := boundary (u+1)
  let U : ℝ := u
  have hun : (88:ℝ) ≤ U := by dsimp [U]; exact_mod_cast hu
  have up : 0 < U := by linarith
  have bpos (v : ℕ) : 0 < boundary v := rpow_pos_of_pos (by norm_num) _
  have hab : a ≤ b := rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ u) (by norm_num))
  have alog : log a = U/4 * log 2 := boundary_log _
  have blog : log b = (U+1)/4 * log 2 := by
    show log (boundary (u+1)) = _
    rw [boundary_log]
    push_cast
    rfl
  have minlog : (0.1725:ℝ)*U ≤ log a := by
    rw [alog]
    have loglo : (0.69:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right loglo up.le]
  have age : (2:ℝ)^22 ≤ a := by
    unfold a boundary
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hun]
  have error : D b - D a ≤ 78/U^3 := by
    rcases le_or_gt 248 u with high | low
    · have hru : (248:ℝ) ≤ U := by dsimp [U]; exact_mod_cast high
      have L26 : (26:ℝ) ≤ 0.1725 * U := by linarith only [hru]
      have width : log (b/a) ≤ 0.7 := by
        rw [log_div (bpos _).ne' (bpos _).ne', blog, alog]
        linarith only [Real.log_two_lt_d9]
      have raw := (abs_le.mp (reciprocal_error h
        ((by norm_num : (2:ℝ) ≤ (2:ℝ)^22).trans age) hab L26 minlog width)).2
      apply raw.trans
      have U2 : (248:ℝ)^2 ≤ U^2 := pow_le_pow_left₀ (by norm_num) hru 2
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        650 * U^3 ≤ 78 * 0.1725^5 * 248^2 * U^3 := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ 78 * 0.1725^5 * U^2 * U^3 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U2 (by norm_num)) (by positivity)
        _ = 78 * (0.1725*U)^5 := by ring
    · have hb : b ≤ 10^19 := by
        have hu248 : (↑(u+1):ℝ) ≤ 248 := by exact_mod_cast (show u+1 ≤ 248 by omega)
        unfold b boundary
        calc
          _ ≤ (2:ℝ)^(62:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu248])
          _ ≤ 10^19 := by rw [show (62:ℝ) = ((62:ℕ):ℝ) by norm_num, rpow_natCast]; norm_num
      have a14 : 1427 ≤ a := (by norm_num : (1427:ℝ) ≤ (2:ℝ)^22).trans age
      have raw := root_difference_upper root a14 hab hb (by positivity : 0 < 0.1725*U)
        minlog (by positivity : 0 < 2048*(U/88)^2) (quarter_sqrt_growth hu)
      apply raw.trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      convert mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 78*0.1725*2048/88^2 by norm_num)
        (pow_nonneg up.le 3) using 1
      ring
  have lgp : 0 < log a := (by positivity : 0 < 0.1725*U).trans_le minlog
  have lgb : 0 < log b := lgp.trans_le (log_le_log (bpos _) hab)
  have scaling : log (log b) - log (log a) = log (1+1/U) := by
    rw [← log_div lgb.ne' lgp.ne', blog, alog]
    congr 1
    field_simp [up.ne', (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have lbound := (DyadicPrimeMass.log_bounds (by positivity : 0 ≤ 1/U)).2
  rw [show (∑ p ∈ block u (u+1), 1/(p:ℝ)) =
    Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ from PrimeMass.bin_eq (Nat.floor_mono hab)]
  unfold D at error
  calc
    _ ≤ log (log b) - log (log a) + 78/U^3 := by linarith only [error]
    _ ≤ (1/U) - (1/U)^2/2 + (1/U)^3/3 + 78/U^3 := by rw [scaling]; exact add_le_add lbound le_rfl
    _ ≤ _ := by
      change _ ≤ 1/U - 1/(2*U^2) + 79/U^3
      rw [show 1/U - (1/U)^2/2 + (1/U)^3/3 + 78/U^3 =
        1/U - 1/(2*U^2) + (78+1/3)/U^3 by ring]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end
end OppermannP2.ExplicitPrimeEstimates
