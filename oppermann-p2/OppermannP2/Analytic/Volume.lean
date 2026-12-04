import OppermannP2.Analytic.VolumeBase
import OppermannP2.SievePointwise
import LegendreP2.MertensProduct
import LegendreP2.DyadicPrimeMass

namespace OppermannP2.Volume

open Finset Real LegendreP2 LegendreP2.BlockSieve LegendreP2.CompletePrimes LegendreP2.Cutpoints
noncomputable section

-- The product and density bounds adapt LegendreP2/JournalVolume.lean
-- (Apache-2.0) and use the same exact rounded product at 2^22.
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
  have vb : b ≤ V B := (div_le_iff₀ (by norm_num : (0:ℝ)<2^60)).mpr (by simpa [mul_comm] using VolumeBase.base)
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

/-- The primes excluded from the actual half-interval sieve. An integral
cutoff, if prime, is itself allowed to divide a retained integer. -/
def sievePrimes (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter Nat.Prime

@[simp] theorem mem_sievePrimes {z : ℝ} {p : ℕ} :
    p ∈ sievePrimes z ↔ p.Prime ∧ (p : ℝ) < z := by
  simp [sievePrimes, Nat.lt_ceil, and_comm]

theorem rough_iff {z : ℝ} {m : ℕ} :
    Rough (sievePrimes z) m ↔ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ) := by
  constructor
  · intro h p hp hd
    by_contra! hz
    exact h p (mem_sievePrimes.mpr ⟨hp,hz⟩) hd
  · intro h p hp hd
    exact (mem_sievePrimes.mp hp).2.not_ge (h p (mem_sievePrimes.mp hp).1 hd)

/-- This is the same roughness predicate used in the positive support of
each half tent. -/
theorem mem_halfSupport_iff_rough {n a m : ℕ} {z : ℝ} :
    m ∈ SievePointwise.halfSupport n a z ↔
      (a < m ∧ m < a + 2 * halfRadius n) ∧ Rough (sievePrimes z) m := by
  rw [SievePointwise.mem_halfSupport, rough_iff]

def sieveVolume (z : ℝ) : ℝ := V (sievePrimes z)

theorem sieveVolume_pos (z : ℝ) : 0 < sieveVolume z :=
  V_pos (fun _ hp => (mem_sievePrimes.mp hp).1)

/-- The checked integer is a lower enclosure for the actual open product
at the base cutoff, with all primes below it verified by the sieve. -/
theorem base_product :
    (42447883614880862:ℝ) ≤ (2:ℝ)^60 * sieveVolume ((2:ℝ)^22) := by
  have hset : sievePrimes ((2:ℝ)^22) = primeSet limit := by
    ext p
    rw [mem_sievePrimes, primeSet_spec le_rfl]
    have h : (p:ℝ) < (2:ℝ)^22 ↔ p < limit := by
      rw [show (2:ℝ)^22 = (limit:ℝ) by norm_num [limit]]
      norm_cast
    rw [h,and_comm]
  rw [sieveVolume, hset]
  exact VolumeBase.base

/-- The exact prime product and the reciprocal-prime estimate together give
the sieve density needed by the half-interval argument. -/
theorem density {C z : ℝ} (hd : Dusart56 C) (hz : (2:ℝ)^22 ≤ z) :
    0.561 < sieveVolume z * log z :=
  density_set hd hz _ (fun _ h => ⟨(mem_sievePrimes.mp h).1,(mem_sievePrimes.mp h).2.le⟩)

/-- The D9 normalization with this actual prime product and half radius. -/
theorem half_normalization {C : ℝ} (hd : Dusart56 C) {n Z : ℕ} (hn : 1999 ≤ n)
    (hZ : 88 ≤ Z) :
    let z := (2:ℝ)^((Z:ℝ)/4)
    Real.sqrt ((n^2 + 2*n : ℕ) : ℝ) ≤
      (31:ℝ)/50 * Z * (halfRadius n * sieveVolume z) := by
  dsimp only
  let z := (2:ℝ)^((Z:ℝ)/4)
  have hz : (2:ℝ)^22 ≤ z := by
    dsimp [z]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hZ' : (88:ℝ) ≤ Z := by exact_mod_cast hZ
    push_cast
    linarith
  exact SievePointwise.halfTent_normalization hn (sieveVolume_pos z).le
    ((by norm_num : (14/25:ℝ) < 0.561).trans (density hd hz)).le

/-- The weaker volume bound used to normalize the large-parameter estimates
also applies starting at the half-interval threshold 2490. -/
theorem tail_density {C L : ℝ} (hd : Dusart56 C) (hL : 2490 ≤ L) :
    4 / L < sieveVolume (exp ((31/250:ℝ) * L)) := by
  have hz : (2:ℝ)^22 ≤ exp ((31/250:ℝ) * L) := by
    rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2^22), Real.log_pow]
    linarith only [Real.log_two_lt_d9, hL]
  have hdensity := density hd hz
  rw [Real.log_exp] at hdensity
  apply (div_lt_iff₀ (by linarith : 0 < L)).mpr
  nlinarith only [hdensity]

/-- The physical-pair replay's ratio of the two actual prime products.
The reciprocal-prime bound pays also for an included endpoint. -/
theorem quarter_product_ratio {C : ℝ} (hd : Dusart56 C) {Z v : ℕ}
    (large : 160 ≤ Z) (range : Z ≤ v) :
    let a := DyadicPrimeMass.boundary Z
    let b := DyadicPrimeMass.boundary v
    (Z : ℝ) / v * (27^4 / (27^4+11) : ℝ) ≤ sieveVolume b / sieveVolume a := by
  dsimp only
  let a := DyadicPrimeMass.boundary Z
  let b := DyadicPrimeMass.boundary v
  let ε : ℝ := 11 / 27^4
  let N : ℕ := 2^40 - 1
  let R := sievePrimes b \ sievePrimes a
  have largeR : (160:ℝ) ≤ Z := by exact_mod_cast large
  have zp : (0:ℝ) < Z := by linarith
  have vp : (0:ℝ) < v := zp.trans_le (by exact_mod_cast range)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast range) (by norm_num))
  have ha : (2:ℝ)^40 ≤ a := by
    dsimp [a,DyadicPrimeMass.boundary]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have alog : (27:ℝ) ≤ log a := by
    rw [show log a = (Z:ℝ)/4 * log 2 from DyadicPrimeMass.boundary_log _]
    have bound := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
      (show (0:ℝ) ≤ (Z:ℝ)/4 by positivity)
    nlinarith only [bound, largeR]
  have cut : (N:ℝ) < a := (by norm_num [N] : (N:ℝ) < (2:ℝ)^40).trans_le ha
  have base : (2278383:ℝ) ≤ a := (by norm_num : (2278383:ℝ) ≤ (2:ℝ)^40).trans ha
  have mem (p : ℕ) (hp : p ∈ R) : p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b := by
    obtain ⟨hb, ha⟩ := mem_sdiff.mp hp
    have pb := mem_sievePrimes.mp hb
    exact ⟨pb.1, le_of_not_gt (fun h => ha (mem_sievePrimes.mpr ⟨pb.1,h⟩)), pb.2.le⟩
  have err : (2/5:ℝ)/(log a)^3 ≤ (2/5:ℝ)/27^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) alog 3)
  have budget : (2/5:ℝ)/(log a)^3 + 2*(N:ℝ)⁻¹ ≤ log (1+ε) :=
    (add_le_add_left err _).trans <|
      (by norm_num [N, ε] :
        (2/5:ℝ)/27^3 + 2*(N:ℝ)⁻¹ ≤ 2*ε/(ε+2)).trans
        (Real.le_log_one_add_of_nonneg (by norm_num [ε]))
  have reciprocal := MertensProduct.ratio hd R hab base (by decide +kernel : 0 < N)
    cut mem (by norm_num [ε] : 0 ≤ ε) budget
  have logarithm : log b / log a = (v:ℝ) / Z := by
    rw [show log b = (v:ℝ)/4*log 2 from DyadicPrimeMass.boundary_log _,
        show log a = (Z:ℝ)/4*log 2 from DyadicPrimeMass.boundary_log _]
    field_simp [zp.ne', (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  let U := (1+ε)*((v:ℝ)/Z)
  have inv : (V R)⁻¹ ≤ U := reciprocal.trans_eq (by dsimp [U]; rw [← logarithm]; ring)
  have vr : 0 < V R := V_pos (fun p hp => (mem p hp).1)
  have sub : sievePrimes a ⊆ sievePrimes b := by
    intro p hp
    obtain ⟨hprime, hlt⟩ := mem_sievePrimes.mp hp
    exact mem_sievePrimes.mpr ⟨hprime, hlt.trans_le hab⟩
  have union : sievePrimes a ∪ R = sievePrimes b := by
    exact union_sdiff_self_eq_union.trans (union_eq_right.mpr sub)
  have prod_split : sieveVolume b = sieveVolume a * V R := by
    unfold sieveVolume
    rw [← union]
    exact prod_union disjoint_sdiff
  change _ ≤ sieveVolume b / sieveVolume a
  rw [show sieveVolume b / sieveVolume a = V R by
    rw [prod_split]
    field_simp [(sieveVolume_pos a).ne']]
  have upos : 0 < U := by dsimp [U, ε]; positivity
  refine le_of_mul_le_mul_right ?_ upos
  have exact_recip : ((Z:ℝ)/v*(27^4/(27^4+11):ℝ))*U = 1 := by
    dsimp [U, ε]
    field_simp [zp.ne',vp.ne']
  rw [exact_recip, mul_comm]
  simpa only [inv_mul_cancel₀ vr.ne'] using mul_le_mul_of_nonneg_right inv vr.le

end
end OppermannP2.Volume
