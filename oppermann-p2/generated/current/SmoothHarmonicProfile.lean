import SmoothOddHarmonic
import SmoothReciprocalEnergy

/-! Normalized harmonic mass of any logarithmic interval of odd smooth
squarefree integers. The same prime-tail comparison as for the second
moment applies, because dividing an interval by a prime keeps its width. -/

namespace OppermannP2.SmoothHarmonicProfile

open Finset Real
open ScoreSieveCoprime (dividedAxis)
open SmoothReciprocalEnergy (primeMass PrimeTailBound)

noncomputable section
open scoped Classical

def normalizedWidth (a b : ℝ) : ℝ := 1+(log b-log a)/2

private theorem width_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 < normalizedWidth a b := by
  have h := log_le_log ha hab
  unfold normalizedWidth
  linarith only [h]

private theorem width_div {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    normalizedWidth (a/p) (b/p) = normalizedWidth a b := by
  unfold normalizedWidth
  rw [log_div (ha.trans_le hab).ne' hp.ne', log_div ha.ne' hp.ne']
  ring

def mass (A : Finset ℕ) (a b : ℝ) : ℝ := (∑ m ∈ A, 1/(m : ℝ))/normalizedWidth a b

def Supported (P A : Finset ℕ) (a b : ℝ) : Prop :=
  ∀ m ∈ A, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ Odd m ∧ Squarefree m ∧ m.primeFactors ⊆ P

private theorem support_div {P A : Finset ℕ} {a b : ℝ} {p : ℕ} (hp : p.Prime)
    (support : Supported P A a b) : Supported P (dividedAxis A p) (a/p) (b/p) := by
  intro m hm
  obtain ⟨low, high, odd, squarefree, subset⟩ :=
    support (p*m) ((ScoreSieveCoprime.mem_dividedAxis hp.pos).mp hm)
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  push_cast at low high
  have divides : m ∣ p*m := dvd_mul_left _ _
  exact ⟨(div_le_iff₀ pp).mpr (by simpa only [mul_comm] using low),
    (le_div_iff₀ pp).mpr (by simpa only [mul_comm] using high), (Nat.odd_mul.mp odd).2,
    squarefree.squarefree_of_dvd divides, (Nat.primeFactors_mono divides squarefree.ne_zero).trans subset⟩

theorem mass_le_one {P A : Finset ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (support : Supported P A a b) : mass A a b ≤ 1 := by
  rw [mass, div_le_iff₀ (width_pos ha hab), one_mul]
  exact SmoothOddHarmonic.reciprocal_sum_le A ha hab
    (fun m hm => ⟨(support m hm).1, (support m hm).2.1, (support m hm).2.2.1⟩)

private theorem removal_bound {P A : Finset ℕ} {a b s T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (sp : 0 < s) (tp : 1 < T)
    (lower : s*log T ≤ log a) (support : Supported P A a b)
    (primes : ∀ p ∈ P, p.Prime) :
    mass A a b ≤ (∑ p ∈ P, primeMass T p*mass (dividedAxis A p) (a/p) (b/p))/s := by
  have lp := log_pos tp
  have hwidth := width_pos ha hab
  have lowerSum : (s*log T)*(∑ m ∈ A, 1/(m : ℝ)) ≤ ∑ m ∈ A, log m*(1/(m : ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right
      (lower.trans (log_le_log ha (support m hm).1)) (by positivity))
  rw [SmoothReciprocalEnergy.logarithm_split (fun m => 1/(m : ℝ))
    (fun m hm => (support m hm).2.2.2.1) (fun m hm => (support m hm).2.2.2.2) primes] at lowerSum
  have factor :
      (∑ p ∈ P, primeMass T p*mass (dividedAxis A p) (a/p) (b/p))*(log T*normalizedWidth a b) =
        ∑ p ∈ P, ∑ m ∈ dividedAxis A p, log p*(1/((p*m:ℕ):ℝ)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    have pp : 0 < (p : ℝ) := by exact_mod_cast (primes p hp).pos
    rw [primeMass, mass, width_div ha hab pp]
    rw [show (log p/((p:ℝ)*log T))*((∑ m ∈ dividedAxis A p, 1/(m:ℝ))/normalizedWidth a b)*
        (log T*normalizedWidth a b) = (log p/p)*(∑ m ∈ dividedAxis A p, 1/(m:ℝ)) by
          field_simp [pp.ne',lp.ne',hwidth.ne']]
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    have mp : 0 < (m : ℝ) := (div_pos ha pp).trans_le ((support_div (primes p hp) support) m hm).1
    push_cast
    field_simp [pp.ne',mp.ne']
  apply (le_div_iff₀ sp).mpr
  apply le_of_mul_le_mul_right _ (mul_pos lp hwidth)
  rw [factor, mass, show (∑ m ∈ A, 1/(m:ℝ))/normalizedWidth a b*s*(log T*normalizedWidth a b) =
      (s*log T)*(∑ m ∈ A, 1/(m:ℝ)) by field_simp [hwidth.ne']]
  exact lowerSum

def IntervalBound (P : Finset ℕ) (T : ℝ) (bins j : ℕ) (bound : ℝ) : Prop :=
  ∀ {A : Finset ℕ} {a b : ℝ}, 0 < a → a ≤ b → (j:ℝ)/bins*log T ≤ log a →
    Supported P A a b → mass A a b ≤ bound

/-- The same profile applies to all real endpoints and all smoothness
thresholds satisfying one explicit prime-tail estimate. -/
theorem interval_bound_profile {P : Finset ℕ} {T epsilon : ℝ} {bins : ℕ}
    (tp : 1 < T) (np : 0 < bins) (primes : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ T)
    (tail : PrimeTailBound P T epsilon) (profile : ℕ → ℝ) (nn : 0 ≤ profile)
    (decreases : Antitone profile) (initial : ∀ k ≤ bins, 1 ≤ profile k)
    (next : ∀ j, bins < j → min (profile (j-1)) (((∑ i ∈ range bins,profile (j-bins+i))/bins+
      epsilon*profile (j-bins))/((j:ℝ)/bins)) ≤ profile j) (j : ℕ) :
    IntervalBound P T bins j (profile j) := by
  have lp := log_pos tp
  have bp : 0 < (bins : ℝ) := by exact_mod_cast np
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro A a b ha hab lower support
    by_cases small : j ≤ bins
    · exact (mass_le_one ha hab support).trans (initial j small)
    have big : bins < j := Nat.lt_of_not_ge small
    have jp : 0 < (j : ℝ) := by exact_mod_cast np.trans big
    refine (le_min ?_ ?_).trans (next j big)
    · apply ih (j-1) (by omega) ha hab _ support
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ bp.le) lp.le).trans lower
      exact_mod_cast Nat.sub_le j 1
    · refine (removal_bound ha hab (div_pos jp bp) tp lower support
        (fun p hp => (primes p hp).1)).trans (div_le_div_of_nonneg_right ?_ (div_pos jp bp).le)
      apply SmoothReciprocalEnergy.quotient_profile_bound tp np primes tail profile nn decreases
      intro p hp i hi position
      have pp : 0 < (p : ℝ) := by exact_mod_cast (primes p hp).1.pos
      apply ih (j-bins+i) (by omega) (div_pos ha pp) (div_le_div_of_nonneg_right hab pp.le) _
        (support_div (primes p hp).1 support)
      rw [log_div ha.ne' pp.ne', Nat.cast_add, Nat.cast_sub big.le]
      have bound := mul_le_mul_of_nonneg_right position lp.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ lp.ne'] at bound
      have mesh : ((j:ℝ)-bins+i)/bins*log T = (j:ℝ)/bins*log T-log T+(i:ℝ)/bins*log T := by
        field_simp [bp.ne']
      rw [mesh]
      linarith only [lower, bound]

#print axioms mass_le_one
#print axioms interval_bound_profile

end
end OppermannP2.SmoothHarmonicProfile
