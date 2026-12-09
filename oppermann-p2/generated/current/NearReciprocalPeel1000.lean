import SmoothProfileRecurrence

/-! Keep the quadratic marked energy on the whole physical rectangle.
The least expensive harmonic bound can be chosen before applying the
single marked Cauchy inequality. -/

namespace OppermannP2.NearReciprocalPeel1000

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open SmoothProfileRecurrence (profile profile_nonneg)
open private marked_fibre from SmoothProfileRecurrence
open scoped Classical

noncomputable section

def harmonic44 : SmoothProfileRecurrence.Parameters := ⟨44, 0, 1213175376274, 100000000000000⟩

def square44 : SmoothProfileRecurrence.Parameters := ⟨44, 4, 1213175376274, 100000000000000⟩

private theorem prime_tail_44 {T : ℝ} (ht : (2 : ℝ)^44 ≤ T) (P : Finset ℕ)
    (primes : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) :
    SmoothReciprocalEnergy.PrimeTailBound P T 0.01213175376274 := by
  have one : (1 : ℝ) < (2 : ℝ)^44 := by norm_num
  have tp := one.trans_le ht
  have hLog := log_le_log (zero_lt_one.trans one) ht
  rw [log_pow] at hLog
  have eps : 0.37/log T ≤ (0.01213175376274 : ℝ) :=
    (div_le_iff₀ (log_pos tp)).mpr (by
      have low : (44*0.6931471803 : ℝ) ≤ log T := by
        norm_num at hLog
        linarith only [hLog, log_two_gt_d9]
      linarith only [low])
  exact fun u hu => (SmoothPrimeTail.prime_tail_bound tp P primes u hu).trans
    (add_le_add le_rfl eps)

theorem harmonic_at44 {T : ℝ} (ht : (2 : ℝ)^44 ≤ T) (P : Finset ℕ)
    (primes : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothHarmonicProfile.IntervalBound P T 32 j (profile harmonic44 j) :=
  SmoothProfileRecurrence.harmonic_bound harmonic44 (by decide)
    ((by norm_num : (1 : ℝ) < 2^44).trans_le ht)
    (fun q hq => ⟨(primes q hq).1, (primes q hq).2.2⟩)
    (by
      convert prime_tail_44 ht P primes using 2
      norm_num [SmoothProfileRecurrence.error, harmonic44]) j

theorem square_at44 {T : ℝ} (ht : (2 : ℝ)^44 ≤ T) (P : Finset ℕ)
    (primes : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothReciprocalEnergy.BoxBound P T 32 j (profile square44 j) :=
  SmoothProfileRecurrence.square_bound square44 (by decide) (by decide)
    ((by norm_num : (1 : ℝ) < 2^44).trans_le ht) ht
    (fun q hq => ⟨(primes q hq).1, (primes q hq).2.2⟩)
    (by
      convert prime_tail_44 ht P primes using 2
      norm_num [SmoothProfileRecurrence.error, square44]) j

def peeled (A : Finset ℕ) (lead : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  (A.filter (fun q => lead q = p)).image fun q => q/p

/-- The exact harmonic mass splits along a selected prime. Each
quotient fibre is injective before summing over the selected primes. -/
theorem harmonic_identity {A P : Finset ℕ} (lead : ℕ → ℕ)
    (inside : ∀ q ∈ A, lead q ∈ P)
    (divides : ∀ q ∈ A, 0 < lead q ∧ lead q ∣ q) :
    (∑ q ∈ A, 1/(q : ℝ)) =
      ∑ p ∈ P, (1/(p : ℝ))*(∑ v ∈ peeled A lead p, 1/(v : ℝ)) := by
  rw [← sum_fiberwise_of_maps_to (t := P) inside (fun q => (1 : ℝ)/q)]
  apply sum_congr rfl
  intro p hp
  let F := A.filter (fun q => lead q = p)
  have product (q : ℕ) (hq : q ∈ F) : p*(q/p) = q := by
    have h := mem_filter.mp hq
    exact Nat.mul_div_cancel' (h.2 ▸ (divides q h.1).2)
  have injective : Set.InjOn (fun q => q/p) (↑F : Set ℕ) := by
    intro q hq r hr eq
    change q/p = r/p at eq
    exact (product q hq).symm.trans ((congrArg (fun x : ℕ => p*x) eq).trans (product r hr))
  change (∑ q ∈ F, 1/(q : ℝ)) =
    (1/(p : ℝ))*(∑ v ∈ F.image (fun q => q/p), 1/(v : ℝ))
  rw [sum_image injective,mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [div_mul_div_comm, one_mul]
  congr 1
  exact_mod_cast (product q hq).symm

theorem harmonic_of_peel {A P : Finset ℕ} {B : ℝ} (lead : ℕ → ℕ)
    (inside : ∀ q ∈ A, lead q ∈ P)
    (divides : ∀ q ∈ A, 0 < lead q ∧ lead q ∣ q)
    (remaining : ∀ p ∈ P, (∑ v ∈ peeled A lead p, 1/(v : ℝ)) ≤ B) :
    (∑ q ∈ A, 1/(q : ℝ)) ≤ (∑ p ∈ P, 1/(p : ℝ))*B := by
  rw [harmonic_identity lead inside divides,sum_mul]
  exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (remaining p hp) (by positivity))

/-- Peeling a whole leading-prime interval uses one profile index for
all possible residual intervals, whose endpoints may depend on the prime. -/
theorem harmonic_of_peel_44 {A P Q : Finset ℕ} {T spanLog : ℝ} {j : ℕ}
    (lead : ℕ → ℕ) (lower upper : ℕ → ℝ)
    (inside : ∀ q ∈ A, lead q ∈ P) (divides : ∀ q ∈ A, 0 < lead q ∧ lead q ∣ q)
    (ht : (2 : ℝ)^44 ≤ T)
    (primes : ∀ q ∈ Q, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T)
    (span : ∀ p ∈ P, 0 < lower p ∧ lower p ≤ upper p ∧
      (j : ℝ)/32*log T ≤ log (lower p) ∧ log (upper p)-log (lower p) ≤ spanLog ∧
      SmoothHarmonicProfile.Supported Q (peeled A lead p) (lower p) (upper p)) :
    (∑ q ∈ A, 1/(q : ℝ)) ≤
      (∑ p ∈ P, 1/(p : ℝ))*(profile harmonic44 j*(1+spanLog/2)) := by
  apply harmonic_of_peel lead inside divides
  intro p hp
  obtain ⟨pos,order,low,wide,supp⟩ := span p hp
  have cost := harmonic_at44 ht Q primes j pos order low supp
  have widthpos : 0 < SmoothHarmonicProfile.normalizedWidth (lower p) (upper p) := by
    unfold SmoothHarmonicProfile.normalizedWidth
    linarith only [log_le_log pos order]
  unfold SmoothHarmonicProfile.mass at cost
  refine ((div_le_iff₀ widthpos).mp cost).trans ?_
  apply mul_le_mul_of_nonneg_left _ (profile_nonneg _ _)
  unfold SmoothHarmonicProfile.normalizedWidth
  linarith only [wide]

/-- The same marked reciprocal prime-square estimate accepts any bound
on the ordinary quotient mass, including the largest-prime peel. -/
theorem marked_mass_bound {A : Finset ℕ} {M C w B : ℝ}
    (mp : 0 < M) (hc : 77 ≤ C) (theta : Theta4) (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M ∧
      (tag m).Prime ∧ tag m ∣ m ∧ C ≤ log (tag m) ∧ |weight (tag m)| ≤ w)
    (mass : (∑ q ∈ MarkedReciprocalEnergy.quotients A tag, 1/(q : ℝ)) ≤ B) :
    4*M*(∑ m ∈ A, (weight (tag m)/(m : ℝ))^2) ≤ (2.004*w^2/C)*B := by
  let Q := MarkedReciprocalEnergy.quotients A tag
  have inside (m : ℕ) (hm : m ∈ A) : m/tag m ∈ Q := mem_image_of_mem _ hm
  have cp : 0 < C := by linarith only [hc]
  calc
    _ ≤ (2.004*w^2/C)*(∑ q ∈ Q, 1/(q : ℝ)) := by
      rw [← sum_fiberwise_of_maps_to (t := Q) inside
        (fun m => (weight (tag m)/(m : ℝ))^2),mul_sum,mul_sum]
      apply sum_le_sum
      intro q hq
      have qp : (0 : ℝ) < q := by
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hq
        have factor : (tag m : ℝ)*((m/tag m : ℕ) : ℝ) = m := by
          exact_mod_cast Nat.mul_div_cancel' (support m hm).2.2.2.1
        have mpos := mp.trans_le (support m hm).1
        contrapose! mpos
        rw [← factor]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) mpos
      exact marked_fibre mp hc theta tag weight support qp
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)

#print axioms harmonic_at44
#print axioms square_at44
#print axioms harmonic_identity
#print axioms harmonic_of_peel_44
#print axioms marked_mass_bound

end
end OppermannP2.NearReciprocalPeel1000
