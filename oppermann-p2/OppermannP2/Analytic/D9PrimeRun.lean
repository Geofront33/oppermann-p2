import OppermannP2.Analytic.D9GeometricRun

/-! One prime-axis D7 quote pays for a consecutive run of modulus bits. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunLag BrunRectangle

/-- Use one endpoint power and lag certificate for all the modulus bits
of a run whose prime bit, shift, and density bounds are fixed. -/
theorem prime_run_sum {n A p last j a count : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hp : 2≤p) (hj : 1≤j) (hjp : j≤p) (hmax : j≤4096)
    (height : (2:ℕ)^a≤(n^2+2*n)^4) (fits : count≤last+1)
    (M : ℕ→Finset ℕ) (B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (bbox : B⊆Ico (2^p) (2*2^p)) (prime : ∀ q∈B,q.Prime)
    (mw : ∀ k<count, ∀ m∈M k, |w m|≤1) (bc : ∀ d∈B, |c d|≤1)
    {ρw τw lag : ℕ} (mcount : ∀ k<count, ((M k).card:ℝ)≤value τw*((2^(last-k):ℕ):ℝ))
    (bcount : (B.card:ℝ)≤value ρw*((2^p:ℕ):ℝ))
    {words : Powers} (endPowers : ValidPowers p last j a words) (lagPower : PowerWord (-(j:ℤ)) 8 lag) :
    (∑ k∈range count, |halfTentRectangle n A (M k) B w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      value (markedRectangleWord words (primePositiveWord j) (primeNegativeWord j lag) ρw τw) *
        ((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let α : ℝ := originalPositive j
  let β : ℝ := min (4/3) ((2:ℝ)^(-(j:ℝ)/8)+1600/(207*(j:ℝ)))
  let αw := primePositiveWord j
  let βw := primeNegativeWord j lag
  let C := markedRectangleWord words αw βw ρw τw
  have αPos : 0≤α := by
    unfold α originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have βPos : 0≤β := le_min (by norm_num) (by positivity)
  have ρPos : 0≤value ρw := by unfold value; positivity
  have τPos : 0≤value τw := by unfold value; positivity
  have lPos : 0<lengthFactor p j := sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
  have outer := (sqrt_le_sqrt (productWord_sound ρw τw)).trans (rootWord_sound (productWord ρw τw))
  have innerPos : 0≤value (rectangleWord words αw βw) := by unfold value; positivity
  have wordCap : sqrt (value ρw*value τw)*value (rectangleWord words αw βw)≤value C :=
    (mul_le_mul_of_nonneg_right outer innerPos).trans (productWord_sound _ _)
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A (M k) B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value C*(177/250:ℝ)^k+0 := by
    have asQuoted := halfTent_D7_run_word hn hA hjp height (M k) B w c (mbox k hk) bbox
      (mw k hk) bc ρPos τPos αPos βPos (mcount k hk) bcount
      (fun _ hu => (prime_lag_budgets hp hj hjp hmax bbox prime hu).1)
      (fun _ hu => (prime_lag_budgets hp hj hjp hmax bbox prime hu).2)
      (le_refl p) (Nat.sub_le _ _) (le_refl j) (le_refl (j+p))
      (by omega : k+p+(last-k)≤p+last) (le_refl (lengthFactor p j))
      endPowers (primePositiveWord_sound hj) (primeNegativeWord_sound hj lagPower)
    rw [div_self lPos.ne',mul_one] at asQuoted
    apply asQuoted.trans
    rw [add_zero,show sqrt (value ρw*value τw)*((177/250:ℝ)^k*value (rectangleWord words αw βw))=
      (sqrt (value ρw*value τw)*value (rectangleWord words αw βw))*(177/250:ℝ)^k by ring]
    exact mul_le_mul_of_nonneg_right wordCap (by positivity)
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

#print axioms prime_run_sum

end OppermannP2.D9CoarseProfile
