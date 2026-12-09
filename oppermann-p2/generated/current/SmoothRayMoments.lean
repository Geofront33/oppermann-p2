import SmoothPrimeTail
import SmoothProfileTable
import MarkedReciprocalEnergy

/-! Uniform smooth moduli bounds with no independent prime-tail hypothesis. -/

namespace OppermannP2.SmoothRayMoments

open Finset Real

private theorem positivity_at {T : ℝ} (ht : (2:ℝ)^54 ≤ T) :
    1 < T ∧ 37 ≤ log T := by
  have one : (1:ℝ) < 2^54 := by norm_num
  have logs := log_le_log (zero_lt_one.trans one) ht
  rw [log_pow] at logs
  norm_num at logs
  exact ⟨one.trans_le ht, by linarith only [logs,log_two_gt_d9]⟩

private theorem tail {T : ℝ} (ht : (2:ℝ)^54 ≤ T) (P : Finset ℕ) {epsilon : ℝ}
    (he : 0.01 ≤ epsilon) (support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T) :
    SmoothReciprocalEnergy.PrimeTailBound P T epsilon := by
  obtain ⟨tp, logT⟩ := positivity_at ht
  have e : (0.37:ℝ)/log T ≤ 0.01 := (div_le_iff₀ (log_pos tp)).mpr
    (by linarith only [logT])
  intro u hu
  exact (SmoothPrimeTail.prime_tail_bound tp P support u hu).trans
    (add_le_add_right (e.trans he) (1-u))

theorem ordinary {T : ℝ} (ht : (2:ℝ)^54 ≤ T) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T) (j : ℕ) :
    SmoothReciprocalEnergy.BoxBound P T 32 j (SmoothProfileTable.squareProfile j) :=
  SmoothProfileTable.square_bound ht (fun p hp => ⟨(support p hp).1,(support p hp).2.2⟩)
    (tail ht P le_rfl support) j

theorem harmonic {T : ℝ} (ht : (2:ℝ)^54 ≤ T) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T) (j : ℕ) :
    SmoothHarmonicProfile.IntervalBound P T 32 j (SmoothProfileTable.harmonicProfile j) :=
  SmoothProfileTable.harmonic_bound (positivity_at ht).1
    (fun p hp => ⟨(support p hp).1,(support p hp).2.2⟩) (tail ht P (by norm_num) support) j

theorem marked {P A : Finset ℕ} {M C w a b T : ℝ} {j : ℕ}
    (ht : (2:ℝ)^54 ≤ T) (mp : 0 < M) (hc : 100 ≤ C)
    (prime_support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T)
    (tag : ℕ → ℕ) (weight : ℕ → ℝ)
    (support : ∀ m ∈ A, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧
      (tag m).Prime ∧ tag m ∣ m ∧ C ≤ log (tag m) ∧ |weight (tag m)| ≤ w)
    (ha : 0 < a) (hab : a ≤ b) (lower : (j:ℝ)/32*log T ≤ log a)
    (quotient_support : SmoothHarmonicProfile.Supported P (MarkedReciprocalEnergy.quotients A tag) a b) :
    4*M*(∑ m ∈ A,(weight (tag m)/(m:ℝ))^2) ≤
      (2.004*w^2/C)*(SmoothProfileTable.harmonicProfile j*SmoothHarmonicProfile.normalizedWidth a b) :=
  MarkedReciprocalEnergy.bound_of_profile mp hc CompactThetaCount.theta4 tag weight support ha hab
    lower quotient_support (harmonic ht P prime_support j)

#print axioms ordinary
#print axioms harmonic
#print axioms marked

end OppermannP2.SmoothRayMoments
