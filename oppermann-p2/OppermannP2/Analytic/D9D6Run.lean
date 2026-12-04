import OppermannP2.Analytic.D9GeometricRun
import OppermannP2.Analytic.BrunD6Budget

/-! A common quote for a run of D6 rectangles in either orientation. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

/-- Bound the whole run by multiplying the right-end D6 word by a
geometric sum. The same proof handles either growing dyadic axis. -/
theorem d6_run_sum {n A P T a count : ℕ} (hn : 1999≤n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : (2:ℕ)^a≤(n^2+2*n)^4)
    (p t : ℕ→ℕ) (geometry : ∀ k<count, p k≤P ∧ t k≤T ∧ k+p k+t k≤P+T)
    (M B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(t k)) (2*2^(t k)))
    (bbox : ∀ k<count, B k⊆Ico (2^(p k)) (2*2^(p k)))
    (mw : ∀ k<count, ∀ m∈M k, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    {rho tau : ℕ} (mcount : ∀ k<count, ((M k).card:ℝ)≤value tau*((2^(t k):ℕ):ℝ))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤value rho*((2^(p k):ℕ):ℝ))
    {words : Powers} (endPowers : ValidPowers P T P a words) :
    (∑ k∈range count, |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      value (BrunD6Budget.word words rho tau)*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let raw (x y : ℕ) := 2.55*binaryPower ((diagonalNumerator x y x a:ℝ)/8)+
    6.60*sqrt (value rho)*binaryPower ((positiveNumerator x y x a:ℝ)/32)+
    27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator x y x a:ℝ)/32)
  let density := sqrt (value rho*value tau)
  have rhoPos : 0≤value rho := by unfold value; positivity
  have tauPos : 0≤value tau := by unfold value; positivity
  have endQuoted : density*raw P T≤value (BrunD6Budget.word words rho tau) :=
    BrunD6Budget.normalized_word_bound endPowers
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤
        value (BrunD6Budget.word words rho tau)*(177/250:ℝ)^k+0 := by
    obtain ⟨pMono,tMono,room⟩ := geometry k hk
    have decay : raw (p k) (t k)≤(177/250:ℝ)^k*raw P T :=
      d6_run_le_endpoint rhoPos pMono tMono room
    calc
      _ ≤ density*raw (p k) (t k) := BrunD6Budget.normalized hn hA height (M k) (B k) w c
        (mbox k hk) (bbox k hk) (mw k hk) (bc k hk) rhoPos tauPos (mcount k hk) (bcount k hk)
      _ ≤ density*((177/250:ℝ)^k*raw P T) := mul_le_mul_of_nonneg_left decay (sqrt_nonneg _)
      _ = density*raw P T*(177/250:ℝ)^k := by ring
      _ ≤ _ := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right endQuoted (by positivity)
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

#print axioms d6_run_sum

end OppermannP2.D9CoarseProfile
