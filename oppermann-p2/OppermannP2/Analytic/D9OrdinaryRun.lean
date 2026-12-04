import OppermannP2.Analytic.D9GeometricRun

/-! Consecutive D7 boxes with a growing ordinary short axis. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunRectangle

theorem ordinary_run_sum {n A t last j a count : ℕ} (hn : 1999≤n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : (2:ℕ)^a≤(n^2+2*n)^4) (fits : count≤last+1) (shortAxis : j≤last+1-count)
    (M : Finset ℕ) (B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : ∀ k<count, B k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (mw : ∀ m∈M, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    {rho tau : ℕ} (mcount : (M.card:ℝ)≤value tau*((2^t:ℕ):ℝ))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤value rho*((2^(last-k):ℕ):ℝ))
    {words : Powers} (endPowers : ValidPowers last t j a words) :
    (∑ k∈range count, |halfTentRectangle n A M (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      (value (markedRectangleWord words ordinaryPositiveWord ordinaryNegativeWord rho tau)*
        (lengthFactor (last+1-count) j/lengthFactor last j))*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let ratio := lengthFactor (last+1-count) j / lengthFactor last j
  let bill := value (markedRectangleWord words ordinaryPositiveWord ordinaryNegativeWord rho tau)
  have rhoPos : 0≤value rho := by unfold value; positivity
  have tauPos : 0≤value tau := by unfold value; positivity
  have ratioPos : 0≤ratio := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have outer := (sqrt_le_sqrt (productWord_sound rho tau)).trans (rootWord_sound (productWord rho tau))
  have innerPos : 0≤value (rectangleWord words ordinaryPositiveWord ordinaryNegativeWord) := by unfold value; positivity
  have wordCap : sqrt (value rho*value tau)*value (rectangleWord words ordinaryPositiveWord ordinaryNegativeWord)≤bill :=
    (mul_le_mul_of_nonneg_right outer innerPos).trans (productWord_sound _ _)
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A M (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ (bill*ratio)*(177/250:ℝ)^k+0 := by
    have jFits : j≤last-k := by omega
    have L : lengthFactor (last-k) j≤lengthFactor (last+1-count) j :=
      lengthFactor_le_run_start (by omega)
    have priced := halfTent_D7_run_word hn hA jFits height M (B k) w c mbox (bbox k hk) mw (bc k hk)
      rhoPos tauPos (by norm_num : (0:ℝ)≤4/15) (by norm_num : (0:ℝ)≤4/3) mcount (bcount k hk)
      (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^j)).1)
      (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^j)).2)
      (Nat.sub_le _ _) (le_refl t) (le_refl j) (Nat.add_le_add_left (Nat.sub_le _ _) _)
      (by omega : k+(last-k)+t≤last+t) L endPowers ordinary_lag_words.1 ordinary_lag_words.2
    change _ ≤ sqrt (value rho*value tau)*((177/250:ℝ)^k*ratio*value (rectangleWord words ordinaryPositiveWord ordinaryNegativeWord)) at priced
    apply priced.trans
    rw [add_zero,show sqrt (value rho*value tau)*((177/250:ℝ)^k*ratio*value (rectangleWord words ordinaryPositiveWord ordinaryNegativeWord))=
      (sqrt (value rho*value tau)*value (rectangleWord words ordinaryPositiveWord ordinaryNegativeWord))*ratio*(177/250:ℝ)^k by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right wordCap ratioPos) (by positivity)
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

#print axioms ordinary_run_sum

end OppermannP2.D9CoarseProfile
