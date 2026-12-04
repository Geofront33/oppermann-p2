module
public import LegendreP2.JournalVolumeBase
public import LegendreP2.DyadicBlockSource
public import LegendreP2.DyadicPrimeMass
public import LegendreP2.MertensProduct

@[expose] public section
namespace LegendreP2.JournalVolume
open Finset Real BlockSieve Cutpoints CompletePrimes DyadicBlockMachine
noncomputable section

private abbrev A : ℝ := ((2^22:ℕ):ℝ)
private abbrev b : ℝ := 42447883614880862/(2:ℝ)^60
private abbrev slack : ℝ := (2/5)/(log A)^3+1/A

private theorem lower_log : 15.2482 ≤ log A := by
  rw [show A = (2:ℝ)^22 by norm_num, Real.log_pow]
  linarith only [Real.log_two_gt_d9]

private theorem tail {C z : ℝ} (hd : Dusart56 C) (hz : A ≤ z) (R : Finset ℕ)
    (hr : ∀ p ∈ R, p.Prime ∧ 2^22 < p ∧ (p:ℝ) ≤ z) :
    log A * exp (-slack) ≤ V R * log z := by
  have h0 : 0 < log A := (show (0:ℝ) < 15.2482 by norm_num).trans_le lower_log
  have ha : 0 < A := by norm_num
  have lmono : log A ≤ log z := log_le_log ha hz
  have lz := h0.trans_le lmono
  have boundA : 2278383 ≤ A := by norm_num
  have prime (p : ℕ) (hp : p ∈ R) := (hr p hp).1
  have pos := V_pos prime
  have hfloor : 2^22 ≤ ⌊z⌋₊ := Nat.le_floor hz
  have sub : R ⊆ (Ioc (2^22) ⌊z⌋₊).filter Nat.Prime :=
    fun p hp => mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hr p hp).2.1,Nat.le_floor (hr p hp).2.2⟩,prime p hp⟩
  have recip := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
    sub (fun _ _ _ => by positivity)
  rw [PrimeMass.bin_eq hfloor] at recip
  have e := (abs_le.mp (hd z (boundA.trans hz))).2
  have f := (abs_le.mp (hd A boundA)).1
  rw [Nat.floor_natCast] at f
  have cz : (1/5:ℝ)/(log z)^3 ≤ (1/5:ℝ)/(log A)^3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos h0 3) (pow_le_pow_left₀ h0.le lmono 3)
  have err := MertensProduct.extra_tail R (N:=2^22) (by decide)
    (fun p hp => ⟨prime p hp,(hr p hp).2.1⟩)
  have logs : -log (V R) = (∑p∈R, (p:ℝ)⁻¹) + ∑ p∈R, MertensProduct.extra p := by
    unfold V
    rw [log_prod (fun p hp => (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (prime p hp).one_lt))).ne'),
      ←sum_neg_distrib,←sum_add_distrib]
    exact sum_congr rfl fun p _ => by unfold MertensProduct.extra; ring
  have logbound : -slack ≤ log (V R * log z / log A) := by
    rw [log_div (mul_ne_zero pos.ne' lz.ne') h0.ne',log_mul pos.ne' lz.ne']
    dsimp only [slack]
    simp only [one_div] at recip ⊢
    change _ ≤ A⁻¹ at err
    have twice : (2/5:ℝ)/(log A)^3 = (1/5)/(log A)^3 + (1/5)/(log A)^3 := by ring
    rw [twice]
    linarith only [logs,err,recip,e,f,cz]
  have h := exp_le_exp.mpr logbound
  rw [exp_log (div_pos (mul_pos pos lz) h0)] at h
  simpa only [mul_comm] using (le_div_iff₀ h0).mp h

private theorem prime_of_base (p : ℕ) (hp : p ∈ primeSet limit) :
    p.Prime := ((primeSet_spec le_rfl p).mp hp).2

/-- The product inequality before the final decimal relaxation, also valid for
a finite subset of the primes at most z, with either convention at z. -/
theorem product_bound {C z : ℝ} (hd : Dusart56 C) (hz : (2:ℝ)^22 ≤ z)
    (P : Finset ℕ)
    (hp : ∀ p∈P, p.Prime ∧ (p:ℝ) ≤ z) :
    42447883614880862/(2:ℝ)^60 * log ((2:ℝ)^22) *
      exp (-((2/5)/(log ((2:ℝ)^22))^3 + 1/(2:ℝ)^22)) ≤ V P*log z := by
  let B := primeSet limit
  let R := P \ B
  have a : A ≤ z := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
  have h0 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 15.2482) lower_log
  have lz := h0.trans_le (log_le_log (by norm_num : (0:ℝ)<A) a)
  have pr (p : ℕ) (h : p∈R) : p.Prime ∧ 2^22 < p ∧ (p:ℝ)≤z := by
    obtain ⟨pi,pb⟩ := mem_sdiff.mp h
    have big : ¬ p < limit := fun h => pb ((primeSet_spec le_rfl p).mpr ⟨h,(hp p pi).1⟩)
    have hne : p ≠ 2^22 := by
      intro eq
      have := hp p pi
      rw [eq] at this
      exact (by norm_num : ¬ Nat.Prime (2^22)) this.1
    exact ⟨(hp p pi).1, lt_of_le_of_ne (le_of_not_gt big) hne.symm, (hp p pi).2⟩
  have lower := tail hd a R pr
  have vR := V_pos (B:=R) fun p h => (pr p h).1
  have vb : b ≤ V B := (div_le_iff₀ (by norm_num : (0:ℝ)<2^60)).mpr (by simpa [mul_comm] using base)
  have memB : B ∪ R = B ∪ P := union_sdiff_self_eq_union
  have join : V (B ∪ R) = V B*V R := prod_union disjoint_sdiff
  have drop : V (B ∪ R) ≤ V P := by
    rw [memB]
    apply prod_le_prod_of_subset_of_le_one₀ subset_union_right
    · intro p hp'
      have pg : p.Prime := (mem_union.mp hp').elim (prime_of_base p) (fun h => (hp p h).1)
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast pg.one_lt : (1:ℝ)<p))).le
    · intro p _ _
      exact sub_le_self _ (by positivity)
  rw [join] at drop
  have h : b*log A*exp (-slack) ≤ V P*log z := calc
    _ = b*(log A * exp (-slack)) := by ring
    _ ≤ b*(V R*log z) := mul_le_mul_of_nonneg_left lower (by norm_num)
    _ ≤ V B*(V R*log z) := mul_le_mul_of_nonneg_right vb (mul_nonneg vR.le lz.le)
    _ = (V B*V R)*log z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right drop lz.le
  simpa only [b,slack,A,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Numerical relaxation used in the open prime product and its two specializations. -/
theorem density_set {C z : ℝ} (hd : Dusart56 C) (hz : (2:ℝ)^22 ≤ z)
    (P : Finset ℕ)
    (hp : ∀ p∈P,p.Prime ∧ (p:ℝ)≤z) : 0.561 < V P * log z := by
  have h := product_bound hd hz P hp
  have h0 : 0 < log A := (show (0:ℝ) < 15.2482 by norm_num).trans_le lower_log
  have er := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2/5)
    (by norm_num : (0:ℝ)<15.2482^3) (pow_le_pow_left₀ (by norm_num) lower_log 3)
  have small : slack ≤ 0.000114 := by dsimp only [slack]; norm_num [A] at er ⊢; linarith only [er]
  have e : 0.999886 ≤ exp (-slack) := by linarith only [Real.add_one_le_exp (-slack),small]
  have c := mul_le_mul (mul_le_mul_of_nonneg_left lower_log (by norm_num : 0≤b)) e
    (by norm_num) (mul_nonneg (by norm_num) h0.le)
  change b*log ((2:ℝ)^22)*exp _ ≤ _ at h
  have h' : b*log A*exp (-slack) ≤ V P*log z := by simpa only [slack,A,Nat.cast_pow,Nat.cast_ofNat] using h
  exact (by norm_num [b] : (0.561:ℝ) < b*15.2482*0.999886).trans_le (c.trans h')

theorem density {C : ℝ} (hd : Dusart56 C) {z : ℝ} (hz : (2:ℝ)^22 ≤ z) :
    0.56 < V (DyadicMass.primesBelow z) * log z := by
  apply (by norm_num : (0.56:ℝ)<0.561).trans
  exact density_set hd hz _ (fun _ h => ⟨(DyadicMass.mem_primesBelow.mp h).1,(DyadicMass.mem_primesBelow.mp h).2.le⟩)

theorem exponential {C : ℝ} (hd : Dusart56 C) {L : ℝ} (hL : 2500 ≤ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ exp (0.124*L)) : 4/L < V P := by
  have cutoff : (2:ℝ)^22 ≤ exp (0.124*L) := by
    rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2^22),log_pow]
    linarith only [Real.log_two_lt_d9,hL]
  have h := density_set hd cutoff P hp
  rw [log_exp] at h
  apply (div_lt_iff₀ (by linarith : 0<L)).mpr
  nlinarith only [h]

theorem dyadic {C : ℝ} (hd : Dusart56 C) {Z : ℝ} (hZ : 88 ≤ Z) :
    1 / V (DyadicMass.primesBelow ((2:ℝ)^(Z/4))) < 0.31*Z := by
  let z := (2:ℝ)^(Z/4)
  have cutoff : (2:ℝ)^22 ≤ z := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  let P := DyadicMass.primesBelow z
  have hp (p : ℕ) (h : p∈P) := (DyadicMass.mem_primesBelow.mp h).1
  have vp := V_pos hp
  have spec := density hd cutoff
  rw [show log z = (Z/4)*log 2 by dsimp [z]; rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]] at spec
  change 0.56 < V P*((Z/4)*log 2) at spec
  change 1 / V P < 0.31*Z
  apply (div_lt_iff₀ vp).mpr
  have prod := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (mul_nonneg vp.le (by linarith : 0≤Z/4))
  nlinarith only [prod,spec]

/-- Normalization for the original physical triangular-sieve endpoint checks. -/
theorem dyadic_normalization {C : ℝ} (d : Cutpoints.Dusart56 C)
    {v : ℕ} (hv : 100 ≤ v) : (1.002:ℝ) ≤ 124*v/400*V (prefixPrimes v) := by
  let z := DyadicPrimeMass.boundary v
  have cutoff : (2:ℝ)^22 ≤ z := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (100:ℝ) ≤ v := by exact_mod_cast hv
    push_cast; linarith
  have mem (p : ℕ) (hp : p∈prefixPrimes v) : p.Prime ∧ (p:ℝ)≤z := by
    rw [cutoff_prefix,DyadicMass.mem_primesBelow] at hp
    exact ⟨hp.1,hp.2.le⟩
  have pos := V_pos (B:=prefixPrimes v) (fun p h => (mem p h).1)
  have h := density_set d cutoff (prefixPrimes v) mem
  rw [show log z = (v:ℝ)/4*log 2 from DyadicPrimeMass.boundary_log _] at h
  have up := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (mul_nonneg pos.le (by positivity : 0≤(v:ℝ)/4))
  nlinarith only [up,h]

end
end LegendreP2.JournalVolume
