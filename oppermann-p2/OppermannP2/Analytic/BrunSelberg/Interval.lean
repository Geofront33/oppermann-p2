import OppermannP2.Analytic.BrunSelberg.Denominator
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Totient

/-! An upper sieve for a short interval with the error bounded in the
two weight variables. Each divisor condition has rounding error at most one. -/

namespace OppermannP2.BrunSelberg

open Finset Nat Real Sieve SelbergSieve BoundingSieve
open scoped Classical ArithmeticFunction ArithmeticFunction.zeta

noncomputable section

private theorem card_multiples_Ioc (a b d : ℕ) (hd : 0 < d) :
    ((Ioc a b).filter (d ∣ ·)).card = b / d - a / d := by
  have image : (Ioc a b).filter (d ∣ ·) =
      (Ioc (a / d) (b / d)).image (fun k ↦ k * d) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hn⟩
      exact ⟨n / d, ⟨Nat.div_lt_div_of_lt_of_dvd hn ha, Nat.div_le_div_right hb⟩,
        Nat.div_mul_cancel hn⟩
    · rintro ⟨k, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hd).mp ha, Nat.mul_le_of_le_div d k b hb⟩, dvd_mul_left _ _⟩
  rw [image, card_image_of_injective _ (mul_left_injective₀ hd.ne'), Nat.card_Ioc]

private def intervalSieve (a b D : ℕ) (hD : 1 ≤ D) : SelbergSieve where
  support := Ioc a b
  prodPrimes := primorial (D ^ 2)
  prodPrimes_squarefree := primorial_squarefree _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := (b : ℝ) - (a : ℝ)
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [ite_eq_right hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := (D : ℝ) ^ 2
  one_le_level := one_le_pow₀ (by exact_mod_cast hD)

private theorem abs_interval_rem {a b D : ℕ} (hab : a ≤ b) (hD : 1 ≤ D) {d : ℕ}
    (hd : 0 < d) : |(intervalSieve a b D hD).toBoundingSieve.rem d| ≤ 1 := by
  have hν : (intervalSieve a b D hD).nu d = (d : ℝ)⁻¹ := by
    simp [intervalSieve, ArithmeticFunction.zeta_apply_ne hd.ne']
  unfold BoundingSieve.rem BoundingSieve.multSum
  rw [hν]
  change |(∑ n ∈ Ioc a b, if d ∣ n then (1 : ℝ) else 0) -
    (d : ℝ)⁻¹ * ((b : ℝ) - a)| ≤ 1
  rw [Finset.sum_boole, card_multiples_Ioc a b d hd,
    Nat.cast_sub (Nat.div_le_div_right hab),
    ← Nat.floor_div_eq_div (K := ℝ) a d, ← Nat.floor_div_eq_div (K := ℝ) b d]
  have ha₀ : (0 : ℝ) ≤ a / d := by positivity
  have hb₀ : (0 : ℝ) ≤ b / d := by positivity
  rw [abs_le, ← div_eq_inv_mul, sub_div]
  exact ⟨by linarith [Nat.floor_le ha₀, Nat.lt_floor_add_one ((b : ℝ) / d)],
    by linarith [Nat.floor_le hb₀, Nat.lt_floor_add_one ((a : ℝ) / d)]⟩

private theorem errSum_weights {s : SelbergSieve} {D : ℕ} (hlevel : s.level = (D : ℝ) ^ 2)
    (herr : ∀ d > 0, |s.toBoundingSieve.rem d| ≤ 1) :
    s.toBoundingSieve.errSum s.selbergMuPlus ≤ (D : ℝ) ^ 2 := by
  let P := s.prodPrimes
  let w := s.selbergWeights
  let e := s.toBoundingSieve.rem
  let t := P.divisors.filter (· ≤ D)
  have vanished {d : ℕ} (hd : ¬ d ≤ D) : w d = 0 := by
    apply s.selbergWeights_eq_zero
    rw [hlevel]
    exact not_le_of_gt (pow_lt_pow_left₀ (Nat.cast_lt.mpr (lt_of_not_ge hd))
      (Nat.cast_nonneg D) (by decide))
  have lcm_bound (i j : ℕ) (hi : i ∈ P.divisors) (hj : j ∈ P.divisors) :
      |w i * w j| * |e (i.lcm j)| ≤ if i ≤ D ∧ j ≤ D then 1 else 0 := by
    split_ifs with h
    · rw [abs_mul]
      have h₁ : |w i| * |w j| ≤ 1 := by
        simpa using mul_le_mul (s.selberg_bound_weights i) (s.selberg_bound_weights j)
          (abs_nonneg (w j)) zero_le_one
      have hp : 0 < i.lcm j := Nat.lcm_pos (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj)
      have he : |e (i.lcm j)| ≤ 1 := herr _ hp
      simpa only [mul_one] using mul_le_mul h₁ he (abs_nonneg _) zero_le_one
    · rcases not_and_or.mp h with hd | hd <;> simp [vanished hd]
  calc
    s.toBoundingSieve.errSum s.selbergMuPlus ≤
        ∑ d ∈ P.divisors, ∑ i ∈ d.divisors, ∑ j ∈ d.divisors,
          if d = i.lcm j then |w i * w j| * |e d| else 0 := by
      apply sum_le_sum
      intro d _
      change |∑ i ∈ d.divisors, ∑ j ∈ d.divisors,
        if d = i.lcm j then w i * w j else 0| * |e d| ≤ _
      simp_rw [← ite_zero_mul, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ ↦ by split_ifs <;> simp)
    _ = ∑ d ∈ P.divisors, ∑ i ∈ P.divisors, ∑ j ∈ P.divisors,
          if d = i.lcm j then |w i * w j| * |e d| else 0 :=
      Aux.conv_lambda_sq_larger_sum _ _
    _ = ∑ i ∈ P.divisors, ∑ j ∈ P.divisors, |w i * w j| * |e (i.lcm j)| := by
      rw [sum_comm, sum_congr rfl]
      intro i hi
      rw [sum_comm, sum_congr rfl]
      intro j hj
      have h : i.lcm j ∣ P := Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hi, dvd_of_mem_divisors hj⟩
      rw [sum_ite_eq_of_mem' _ _ _ (Nat.mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
    _ ≤ ∑ i ∈ P.divisors, ∑ j ∈ P.divisors, if i ≤ D ∧ j ≤ D then 1 else 0 :=
      sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ lcm_bound i j hi hj
    _ = (t.card : ℝ) ^ 2 := by
      calc
        _ = ∑ i ∈ P.divisors, if i ≤ D then (∑ j ∈ P.divisors, if j ≤ D then (1 : ℝ) else 0)
              else 0 := by
                apply sum_congr rfl
                intro i _
                rw [Aux.ite_sum_zero]
                apply sum_congr rfl
                intro j _
                rw [ite_and]
        _ = ∑ i ∈ t, ∑ _j ∈ t, (1 : ℝ) := by simp only [t, sum_filter]
        _ = _ := by simp [pow_two]
    _ ≤ (D : ℝ) ^ 2 := by
      have hcard : t.card ≤ D := by
        have sub : t ⊆ Icc 1 D := fun d hd ↦ mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
        simpa using Finset.card_le_card sub
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) 2

private theorem prime_count_Ioc_le_of_denom {a b D : ℕ} (hab : a ≤ b) (hD : 1 ≤ D)
    {L : ℝ} (lpos : 0 < L) (hden : L ≤ (intervalSieve a b D hD).selbergBoundingSum) :
    ((Ioc a b |>.filter fun p ↦ p.Prime ∧ D ^ 2 < p).card : ℝ) ≤
      ((b : ℝ) - a) / L + (D : ℝ) ^ 2 := by
  let s := intervalSieve a b D hD
  have prime_subset : (Ioc a b).filter (fun p ↦ p.Prime ∧ D ^ 2 < p) ⊆
      (Ioc a b).filter (fun p ↦ s.prodPrimes.Coprime p) := by
    intro p hp
    obtain ⟨hi, hprime, hlarge⟩ := mem_filter.mp hp
    have hnot : ¬ p ∣ primorial (D ^ 2) := fun hd ↦ not_le_of_gt hlarge
      ((prime_dvd_primorial_iff _ _ hprime).mp hd)
    exact mem_filter.mpr ⟨hi, (hprime.coprime_iff_not_dvd.mpr hnot).symm⟩
  calc
    _ ≤ (((Ioc a b).filter (fun p ↦ s.prodPrimes.Coprime p)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card prime_subset)
    _ = s.toBoundingSieve.siftedSum := by
      unfold BoundingSieve.siftedSum
      change _ = ∑ p ∈ Ioc a b, if s.prodPrimes.Coprime p then (1 : ℝ) else 0
      rw [Finset.sum_boole]
    _ ≤ s.toBoundingSieve.totalMass * s.toBoundingSieve.mainSum s.selbergMuPlus +
        s.toBoundingSieve.errSum s.selbergMuPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ s.selbergUbSieve
    _ ≤ _ := by
      rw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le lpos hden)
        (sub_nonneg.mpr (Nat.cast_le.mpr hab)))
        (errSum_weights rfl (fun _ hd ↦ abs_interval_rem hab hD hd))


/-- The count of primes greater than `D²` in an interval of `b-a`
consecutive integers, using Selberg weights supported on `d ≤ D`. -/
theorem prime_count_Ioc_le {a b D : ℕ} (hab : a ≤ b) (hD : 1 ≤ D) :
    ((Ioc a b |>.filter fun p ↦ p.Prime ∧ D ^ 2 < p).card : ℝ) ≤
      ((b : ℝ) - a) / Real.log ((D : ℝ) + 1) + (D : ℝ) ^ 2 := by
  let s := intervalSieve a b D hD
  have lpos : 0 < Real.log ((D : ℝ) + 1) := Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hD)
  have hden : Real.log ((D : ℝ) + 1) ≤ s.selbergBoundingSum := by
    have hP (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ s.level) : p ∣ s.prodPrimes := by
      apply (prime_dvd_primorial_iff _ _ hp).mpr
      change (p : ℝ) ≤ (D : ℝ) ^ 2 at hle
      exact_mod_cast hle
    have sqrt_level : ⌊Real.sqrt s.level⌋₊ = D := by
      change ⌊Real.sqrt ((D : ℝ) ^ 2)⌋₊ = D
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Nat.floor_natCast]
    have lo := boundingSum_ge_sum s rfl hP
    rw [sqrt_level] at lo
    simp only [one_div] at lo
    exact (by exact_mod_cast Aux.log_add_one_le_sum_inv D :
      Real.log ((D : ℝ) + 1) ≤ ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹).trans lo
  exact prime_count_Ioc_le_of_denom hab hD lpos hden

private theorem sieve_denom_eq {a b D : ℕ} (hD : 1 ≤ D) :
    (intervalSieve a b D hD).selbergBoundingSum =
      ∑ d ∈ (Icc 1 D).filter Squarefree, (d.totient : ℝ)⁻¹ := by
  let P := primorial (D ^ 2)
  let s := intervalSieve a b D hD
  change (∑ d ∈ P.divisors, if (d : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 then
    SelbergSieve.selbergTerms s.toBoundingSieve d else 0) = _
  have hadd (d : ℕ) : (d : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 ↔ d ≤ D := by
    constructor
    · intro h
      by_contra! lt
      exact (not_lt_of_ge h) (pow_lt_pow_left₀ (by exact_mod_cast lt) (Nat.cast_nonneg _) (by decide))
    · intro h
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2
  simp_rw [hadd, ← Finset.sum_filter]
  have hfilter : P.divisors.filter (· ≤ D) = (Icc 1 D).filter Squarefree := by
    ext d
    simp only [mem_filter, mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, hp⟩, hle⟩
      exact ⟨⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hp hd), hle⟩,
        Squarefree.squarefree_of_dvd hd (primorial_squarefree _)⟩
    · rintro ⟨⟨_, hle⟩, hsq⟩
      exact ⟨⟨hsq.dvd_primorial.trans (primorial_dvd_primorial (hle.trans (by nlinarith))),
        (primorial_pos _).ne'⟩, hle⟩
  rw [hfilter]
  apply sum_congr rfl
  intro d hd
  have hpos : d ≠ 0 := by
    have h := (mem_Icc.mp (mem_filter.mp hd).1).1
    omega
  have cast_totient : (d.totient : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at h
    exact h
  rw [SelbergSieve.selbergTerms_apply, cast_totient, mul_inv, ← Finset.prod_inv_distrib]
  simp only [one_div]
  congr 1
  · simp [s, intervalSieve, ArithmeticFunction.zeta_apply_ne hpos]
  · apply prod_congr rfl
    intro p hp
    simp [s, intervalSieve, ArithmeticFunction.zeta_apply_ne (Nat.prime_of_mem_primeFactors hp).ne_zero]

/-- The exact denominator in the short interval upper-bound sieve. -/
def sieveDenominator (D : ℕ) : ℚ :=
  ∑ d ∈ (Icc 1 D).filter Squarefree, (d.totient : ℚ)⁻¹

/-- Refine the short interval bound using any positive lower bound for its
explicit finite Selberg denominator. -/
theorem prime_count_Ioc_le_of_rational_denom {a b D : ℕ} (hab : a ≤ b) (hD : 1 ≤ D)
    {L : ℚ} (lpos : 0 < L) (hL : L ≤ sieveDenominator D) :
    ((Ioc a b |>.filter fun p ↦ p.Prime ∧ D ^ 2 < p).card : ℝ) ≤
      ((b : ℝ) - a) / (L : ℝ) + (D : ℝ) ^ 2 := by
  apply prime_count_Ioc_le_of_denom hab hD (by exact_mod_cast lpos)
  rw [sieve_denom_eq hD]
  have h : (L : ℝ) ≤ (sieveDenominator D : ℝ) := Rat.cast_le.mpr hL
  unfold sieveDenominator at h
  push_cast at h
  exact h

end

end OppermannP2.BrunSelberg
