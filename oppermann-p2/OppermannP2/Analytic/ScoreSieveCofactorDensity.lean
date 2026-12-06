import OppermannP2.Analytic.DistinctProductMass
import OppermannP2.Analytic.ScoreSieveCofactorPrimeCount

/-! Count a physical axis by a distinguished factor and the reciprocal
mass of the remaining distinct factors. -/

namespace OppermannP2.ScoreSieveCofactorDensity

open Finset Real
open scoped Classical

theorem card_le_cofactor_mass (S : Finset ℕ) (Q : Finset (Finset ℕ))
    (factor : ℕ → ℕ) (cofactor : ℕ → Finset ℕ) (canOccur : Finset ℕ → Finset ℕ) (bound : ℝ)
    (rest : ∀ m ∈ S, cofactor m ∈ Q)
    (factorization : ∀ m ∈ S, factor m * (∏ q ∈ cofactor m, q) = m)
    (possible : ∀ m ∈ S, factor m ∈ canOccur (cofactor m))
    (point : ∀ C ∈ Q, ((canOccur C).card:ℝ) ≤ bound / ((∏ q ∈ C, q : ℕ):ℝ)) :
    (S.card:ℝ) ≤ bound * ∑ C ∈ Q, ∏ q ∈ C, (q:ℝ)⁻¹ := by
  have cardFiber (C : Finset ℕ) : (S.filter (fun m => cofactor m = C)).card ≤ (canOccur C).card := by
    refine card_le_card_of_injOn factor ?_ ?_
    · intro m hm
      obtain ⟨data, eq⟩ := mem_filter.mp hm
      simpa only [eq, mem_coe] using possible m data
    · intro m hm n hn eq
      obtain ⟨md, mc⟩ := mem_filter.mp hm
      obtain ⟨nd, nc⟩ := mem_filter.mp hn
      rw [← factorization m md, ← factorization n nd, eq, mc, nc]
  have grouped := card_eq_sum_card_fiberwise rest
  have groupedReal : (S.card:ℝ) = ∑ C ∈ Q, ((S.filter (fun m => cofactor m = C)).card:ℝ) := by
    exact_mod_cast grouped
  rw [groupedReal, mul_sum]
  apply sum_le_sum
  intro C hC
  refine ((Nat.cast_le.mpr (cardFiber C)).trans (point C hC)).trans_eq ?_
  simp only [Nat.cast_prod, div_eq_mul_inv, prod_inv_distrib]

/-- The trivial one-dimensional integer count costs at most twice the
dyadic left endpoint times the reciprocal of the prescribed cofactor. -/
theorem card_positive_below (S : Finset ℕ) {x : ℝ} (xNN : 0 ≤ x)
    (h : ∀ m ∈ S, 0 < m ∧ (m:ℝ) < x) :
    (S.card:ℝ) ≤ x := by
  by_cases empty : S = ∅
  · subst S
    simpa using xNN
  have xPos : 0 < x := by
    obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr empty
    exact (Nat.cast_pos.mpr (h m hm).1).trans (h m hm).2
  have subset : S ⊆ Ioo 0 ⌈x⌉₊ := fun m hm => mem_Ioo.mpr
    ⟨(h m hm).1, Nat.lt_ceil.mpr (h m hm).2⟩
  have cardBound := card_le_card subset
  rw [Nat.card_Ioo, Nat.sub_zero] at cardBound
  have ceilBound := Nat.ceil_lt_add_one xPos.le
  have one : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr xPos
  have predCast : ((⌈x⌉₊-1:ℕ):ℝ) = (⌈x⌉₊:ℝ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R:=ℝ) one)
  have result : (S.card:ℝ) ≤ (⌈x⌉₊:ℝ)-1 := by
    rw [← predCast]
    exact_mod_cast cardBound
  linarith only [result, ceilBound]

/-- A column without a distinguished prime is priced by the reciprocal
mass of its required factors. The remaining positive quotient has the
trivial integer count. -/
theorem card_le_occupied_factor_density (S : Finset ℕ) (Q : Finset (Finset ℕ))
    (factor : ℕ → ℕ) (cofactor : ℕ → Finset ℕ) {M : ℝ} (Mnn : 0 ≤ M)
    (physical : ∀ m ∈ S, 0 < m ∧ (m:ℝ) < 2*M)
    (rest : ∀ m ∈ S, cofactor m ∈ Q)
    (factorization : ∀ m ∈ S, factor m*(∏ q ∈ cofactor m, q) = m) :
    (S.card:ℝ) ≤ (2*M) * ∑ C ∈ Q, ∏ q ∈ C, (q:ℝ)⁻¹ := by
  let canOccur (C : Finset ℕ) := (S.filter (fun m => cofactor m = C)).image factor
  apply card_le_cofactor_mass S Q factor cofactor canOccur (2*M) rest factorization
    (fun m hm => mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
  intro C hC
  apply card_positive_below (canOccur C) (by positivity)
  intro d hd
  obtain ⟨m, rmem, rfl⟩ := mem_image.mp hd
  obtain ⟨hm, hCofactor⟩ := mem_filter.mp rmem
  have f := factorization m hm
  rw [hCofactor] at f
  obtain ⟨mp, high⟩ := physical m hm
  have productPos : 0 < factor m*(∏ q ∈ C, q) := by rw [f]; exact mp
  have quotientPos := pos_of_mul_pos_left productPos (Nat.zero_le _)
  have cofactorPos := pos_of_mul_pos_right productPos (Nat.zero_le _)
  refine ⟨quotientPos, (lt_div_iff₀ (Nat.cast_pos.mpr cofactorPos)).mpr ?_⟩
  have realFactor : (factor m:ℝ)*((∏ q ∈ C, q : ℕ):ℝ) = m := by exact_mod_cast f
  rw [realFactor]
  exact high

/-- Only a divisor witness for each point is required. The quotient
and the choice of witnesses are eliminated from the conclusion. -/
theorem card_le_divisor_mass (S : Finset ℕ) (Q : Finset (Finset ℕ)) {M : ℝ} (Mnn : 0 ≤ M)
    (physical : ∀ m ∈ S, 0 < m ∧ (m:ℝ) < 2*M)
    (cover : ∀ m ∈ S, ∃ C ∈ Q, (∏ q ∈ C, q) ∣ m) :
    (S.card:ℝ) ≤ (2*M) * ∑ C ∈ Q, ∏ q ∈ C, (q:ℝ)⁻¹ := by
  classical
  let cofactor (m : ℕ) := if h : m ∈ S then (cover m h).choose else ∅
  let factor (m : ℕ) := m / (∏ q ∈ cofactor m, q)
  have picked (m : ℕ) (hm : m ∈ S) : cofactor m ∈ Q ∧ (∏ q ∈ cofactor m, q) ∣ m := by
    simpa only [cofactor, dite_eq_left hm] using (cover m hm).choose_spec
  exact card_le_occupied_factor_density S Q factor cofactor Mnn physical
    (fun m hm => (picked m hm).1) (fun m hm => Nat.div_mul_cancel (picked m hm).2)

/-- A leading prime gives a density bound on its original integer axis.
The logarithmic bound on the prime is transferred to the left endpoint
after division by the cofactor, losing at most `log 2`. -/
theorem card_le_leading_prime_density (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (S : Finset ℕ) (Q : Finset (Finset ℕ)) (factor : ℕ → ℕ) (cofactor : ℕ → Finset ℕ)
    {M ell : ℝ} (Mpos : 0 < M) (hEll : 14 ≤ ell)
    (physical : ∀ m ∈ S, M ≤ (m:ℝ) ∧ (m:ℝ) < 2*M)
    (rest : ∀ m ∈ S, cofactor m ∈ Q)
    (factorization : ∀ m ∈ S, factor m*(∏ q ∈ cofactor m, q) = m)
    (leading : ∀ m ∈ S, (factor m).Prime ∧ ell+log 2 ≤ log (factor m:ℝ)) :
    (S.card:ℝ) ≤ (1.02*M/ell) * ∑ C ∈ Q, ∏ q ∈ C, (q:ℝ)⁻¹ := by
  let canOccur (C : Finset ℕ) := (S.filter (fun m => cofactor m = C)).image factor
  have lp : 0 < ell := by linarith only [hEll]
  apply card_le_cofactor_mass S Q factor cofactor canOccur (1.02*M/ell) rest factorization
    (fun m hm => mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
  intro C hC
  let d : ℕ := ∏ q ∈ C, q
  by_cases empty : canOccur C = ∅
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨m, rmem, _⟩ := mem_image.mp hp
  obtain ⟨mIn, mEq⟩ := mem_filter.mp rmem
  have mPos : 0 < m := Nat.cast_pos.mp (Mpos.trans_le (physical m mIn).1)
  have mp := factorization m mIn
  rw [mEq] at mp
  have dp : 0 < (d:ℝ) := by
    have hn : d ≠ 0 := by
      intro zero
      change factor m*d = m at mp
      simp only [zero, Nat.mul_zero] at mp
      omega
    exact_mod_cast Nat.pos_of_ne_zero hn
  have facts (q : ℕ) (hq : q ∈ canOccur C) :
      q.Prime ∧ M/(d:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*(M/(d:ℝ)) ∧ ell+log 2 ≤ log (q:ℝ) := by
    obtain ⟨n, nr, rfl⟩ := mem_image.mp hq
    obtain ⟨nIn, nEq⟩ := mem_filter.mp nr
    have f := factorization n nIn
    rw [nEq] at f
    have realFactor : (factor n:ℝ)*d = n := by exact_mod_cast f
    obtain ⟨low, high⟩ := physical n nIn
    have up : 2*(M/(d:ℝ)) = (2*M)/(d:ℝ) := by ring
    exact ⟨(leading n nIn).1, (div_le_iff₀ dp).mpr (by rw [realFactor]; exact low),
      by rw [up]; exact (le_div_iff₀ dp).mpr (by rw [realFactor]; exact high.le), (leading n nIn).2⟩
  have xPos : 0 < M/(d:ℝ) := div_pos Mpos dp
  have logHeight : ell ≤ log (M/(d:ℝ)) := by
    obtain ⟨prime, _, high, pLog⟩ := facts p hp
    have bound := log_le_log (Nat.cast_pos.mpr prime.pos) high
    rw [log_mul (by norm_num) xPos.ne'] at bound
    linarith only [bound, pLog]
  have price := ScoreSieveCofactorPrimeCount.dyadic_prime_count theta xPos (hEll.trans logHeight)
    (canOccur C) fun p hp => ⟨(facts p hp).1, (facts p hp).2.1, (facts p hp).2.2.1⟩
  refine price.trans ?_
  change _ ≤ 1.02*M/ell/(d:ℝ)
  rw [show 1.02*M/ell/(d:ℝ) = 1.02*(M/(d:ℝ))/ell by ring]
  exact div_le_div_of_nonneg_left (by positivity) lp logHeight

#print axioms card_le_cofactor_mass
#print axioms card_positive_below
#print axioms card_le_occupied_factor_density
#print axioms card_le_divisor_mass
#print axioms card_le_leading_prime_density

end OppermannP2.ScoreSieveCofactorDensity
