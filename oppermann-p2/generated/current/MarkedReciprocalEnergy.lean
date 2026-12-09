import PrimeReciprocalSquare
import SmoothHarmonicProfile

/-! In a marked long axis, the square norm factors into a prime second
moment and the first moment of the actual ordinary quotients. -/

namespace OppermannP2.MarkedReciprocalEnergy

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open scoped Classical
noncomputable section

def quotients (A : Finset ℕ) (tag : ℕ → ℕ) : Finset ℕ :=
  A.image (fun m => m/tag m)

/-- Each column has one distinguished prime. After grouping by the
quotient, each prime is counted at most once in that quotient's fibre. -/
theorem bound {M C w : ℝ} (mp : 0 < M) (hc : 100 ≤ C) (theta : Theta4)
    (A : Finset ℕ) (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧
      (tag m).Prime ∧ tag m ∣ m ∧ C ≤ log (tag m) ∧ |weight (tag m)| ≤ w) :
    4*M*(∑ m ∈ A,(weight (tag m)/(m:ℝ))^2) ≤
      (2.004*w^2/C)*(∑ a ∈ quotients A tag,1/(a:ℝ)) := by
  let dec (m : ℕ) := m/tag m
  have decompose (m : ℕ) (hm : m ∈ A) : tag m*dec m = m :=
    Nat.mul_div_cancel' (support m hm).2.2.2.1
  have cp : 0 < C := by linarith only [hc]
  rw [← sum_fiberwise_of_maps_to (t := quotients A tag)
    (fun m hm => mem_image_of_mem dec hm : ∀ m ∈ A, dec m ∈ quotients A tag) (fun m =>
      (weight (tag m)/(m:ℝ))^2), mul_sum, mul_sum]
  apply sum_le_sum
  intro a ha
  let fibre := A.filter (fun m => dec m = a)
  let primes := fibre.image tag
  have a_pos : 0 < (a:ℝ) := by
    obtain ⟨m,hm,eq⟩ := mem_image.mp ha
    have mpos : 0 < (m:ℝ) := mp.trans_le (support m hm).1
    have eq' : tag m * a = m := by rw [← eq]; exact decompose m hm
    by_contra! bad
    have hz : a = 0 := Nat.cast_eq_zero.mp (bad.antisymm (Nat.cast_nonneg _))
    simp [hz] at eq'
    exact (lt_irrefl (0:ℝ)) (by simpa only [← eq',Nat.cast_zero] using mpos)
  have hr : 0 < M/a := div_pos mp a_pos
  have products (m : ℕ) (hm : m ∈ fibre) : tag m*a = m := by
    obtain ⟨mem,eq⟩ := mem_filter.mp hm
    rw [← eq]
    exact decompose m mem
  have inject : Set.InjOn tag fibre := by
    intro m hm n hn eq
    rw [← products m hm, ← products n hn, eq]
  have prime_support (p : ℕ) (hp : p ∈ primes) :
      p.Prime ∧ M/a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*(M/a) ∧ C ≤ log p := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨low,high,prime,_,logBound,_⟩ := support m (mem_filter.mp hm).1
    have eq : (tag m:ℝ)*a = (m:ℝ) := by exact_mod_cast products m hm
    refine ⟨prime,(div_le_iff₀ a_pos).mpr (eq ▸ low),?_,logBound⟩
    rw [← mul_div_assoc]
    exact (le_div_iff₀ a_pos).mpr (eq ▸ high)
  have prime_bound := PrimeReciprocalSquare.sum_le hr hc theta primes prime_support
  change 4*M*(∑ m ∈ fibre,(weight (tag m)/(m:ℝ))^2) ≤ _
  have norm (m : ℕ) (hm : m ∈ fibre) :
      (weight (tag m)/(m:ℝ))^2 ≤ (w^2/(a:ℝ)^2)*(1/(tag m:ℝ)^2) := by
    have w_bound := (support m (mem_filter.mp hm).1).2.2.2.2.2
    have weight_bound : weight (tag m)^2 ≤ w^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) w_bound _
    have eq : (tag m:ℝ)*a = (m:ℝ) := by exact_mod_cast products m hm
    rw [div_pow]
    refine (div_le_div_of_nonneg_right weight_bound (sq_nonneg _)).trans_eq ?_
    rw [← eq, mul_pow]
    ring
  calc
    _ ≤ 4*M*(∑ m ∈ fibre,(w^2/(a:ℝ)^2)*(1/(tag m:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum norm) (by positivity)
    _ = 4*M*((w^2/(a:ℝ)^2)*(∑ p ∈ primes,1/(p:ℝ)^2)) := by
      rw [← mul_sum, sum_image inject]
    _ ≤ 4*M*((w^2/(a:ℝ)^2)*(0.501/((M/a)*C))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prime_bound (by positivity)) (by positivity)
    _ = _ := by field_simp [mp.ne', a_pos.ne', cp.ne']; ring

theorem bound_of_profile {P A : Finset ℕ} {M C w a b T B : ℝ} {bins j : ℕ}
    (mp : 0 < M) (hc : 100 ≤ C) (theta : Theta4)
    (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧
      (tag m).Prime ∧ tag m ∣ m ∧ C ≤ log (tag m) ∧ |weight (tag m)| ≤ w)
    (ha : 0 < a) (hab : a ≤ b) (lower : (j:ℝ)/bins*log T ≤ log a)
    (quotient_support : SmoothHarmonicProfile.Supported P (quotients A tag) a b)
    (profile : SmoothHarmonicProfile.IntervalBound P T bins j B) :
    4*M*(∑ m ∈ A,(weight (tag m)/(m:ℝ))^2) ≤
      (2.004*w^2/C)*(B*SmoothHarmonicProfile.normalizedWidth a b) := by
  have wd : 0 < SmoothHarmonicProfile.normalizedWidth a b := by
    unfold SmoothHarmonicProfile.normalizedWidth
    linarith only [log_le_log ha hab]
  have mass_bound := (div_le_iff₀ wd).mp (profile ha hab lower quotient_support)
  exact (bound mp hc theta A tag weight support).trans
    (mul_le_mul_of_nonneg_left mass_bound (by positivity : 0 ≤ 2.004*w^2/C))

#print axioms bound
#print axioms bound_of_profile

end
end OppermannP2.MarkedReciprocalEnergy
