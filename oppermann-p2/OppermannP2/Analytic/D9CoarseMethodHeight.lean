import OppermannP2.Analytic.D9CoarseGeometry
import OppermannP2.Analytic.D9CoarseDirectHeight
import OppermannP2.Analytic.BrunHeightDecay

/-! Every coarse rectangle may use the same height factor while keeping
its original certified powers and shape. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunLag BrunRectangle
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

private theorem height_bound_with_density {x current anchorPrice fee : ℝ} {L H : ℕ}
    (nonnegative : 0 ≤ x) (growth : current ≤ heightDecay (4*L) (4*H)*anchorPrice)
    (price : x*anchorPrice≤fee) :
    x*current≤heightDecay (4*L) (4*H)*fee := by
  have positive := (heightDecay_pos (4*L) (4*H)).le
  calc
    _ ≤ x*(heightDecay (4*L) (4*H)*anchorPrice) :=
      mul_le_mul_of_nonneg_left growth nonnegative
    _ = heightDecay (4*L) (4*H)*(x*anchorPrice) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left price positive

theorem Method.sound_height {n A i r L H : ℕ} (m : Method) (valid : m.valid i r (4*L))
    (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1)) (height : L≤H)
    (score : (2:ℕ)^(4*H)≤(n^2+2*n)^4)
    (P D : Finset ℕ) (w c : ℕ→ℝ)
    (pBox : P⊆Ico (2^i) (2*2^i)) (dBox : D⊆Ico (2^r) (2*2^r))
    (prime : ∀ p∈P, p.Prime) (pWeight : ∀ p∈P, |w p|≤1) (dWeight : ∀ d∈D, |c d|≤1)
    {tau rho : ℕ} (pCount : (P.card:ℝ)≤value rho*(2:ℝ)^i)
    (dCount : (D.card:ℝ)≤value tau*(2:ℝ)^r) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay (4*L) (4*H)*value (m.word tau rho) := by
  have score_order : 4*L≤4*H := Nat.mul_le_mul_left _ height
  have rp : 0≤value rho := by unfold value; positivity
  have tp : 0≤value tau := by unfold value; positivity
  have pc : (P.card:ℝ)≤value rho*((2^i:ℕ):ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using pCount
  have dc : (D.card:ℝ)≤value tau*((2^r:ℕ):ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using dCount
  cases m with
  | early =>
    have cutoff : 43+2*(r+i)+2 ≤ L := by
      change 43+2*(r+i)+2 ≤ (4*L)/4 at valid
      omega
    exact BrunLedger.early_modulus_cell_height hn height cutoff score D P c w dBox pBox dWeight pWeight
  | direct first second =>
    rw [D9TerminalFirst.swap n A]
    exact direct_price_height hn score_order score P D w c pBox dBox pWeight dWeight pCount dCount valid.1 valid.2
  | d6 onPrime powers =>
    cases onPrime
    · rw [D9TerminalFirst.swap n A]
      refine (BrunD6Budget.normalized hn side score P D w c pBox dBox pWeight dWeight tp rp pc dc).trans ?_
      exact (BrunD6Budget.price_height_decay score_order tp).trans
        (mul_le_mul_of_nonneg_left (BrunD6Budget.normalized_word_bound valid) (heightDecay_pos ..).le)
    · refine (BrunD6Budget.normalized hn side score D P c w dBox pBox dWeight pWeight rp tp dc pc).trans ?_
      exact (BrunD6Budget.price_height_decay score_order rp).trans
        (mul_le_mul_of_nonneg_left (BrunD6Budget.normalized_word_bound valid) (heightDecay_pos ..).le)
  | ordinary shift powers =>
    rw [D9TerminalFirst.swap n A]
    refine (halfTent_D7_quarter_score hn side valid.1 score P D w c pBox dBox pWeight dWeight
      tp rp (by norm_num : (0:ℝ)≤4/15) (by norm_num : (0:ℝ)≤4/3) pc dc
      (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^shift)).1)
      (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^shift)).2)).trans ?_
    exact height_bound_with_density (sqrt_nonneg _)
      (BrunLedger.price_height_decay false score_order (4/15) (4/3))
      (BrunLedger.price_endpoint_word false valid.2 ordinary_lag_words.1 ordinary_lag_words.2)
  | prime shift powers lag =>
    obtain ⟨il,sl,fits,cap,checked,lag_power⟩ := valid
    let α : ℝ := originalPositive shift
    let β : ℝ := min (4/3) ((2:ℝ)^(-(shift:ℝ)/8)+1600/(207*(shift:ℝ)))
    have α_nonnegative : 0≤α := by
      unfold α originalPositive
      push_cast
      exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
    have β_nonnegative : 0≤β := le_min (by norm_num) (by positivity)
    refine (halfTent_D7_quarter_score hn side fits score D P c w dBox pBox dWeight pWeight
      rp tp α_nonnegative β_nonnegative dc pc
      (fun _ hu => (prime_lag_budgets il sl fits cap pBox prime hu).1)
      (fun _ hu => (prime_lag_budgets il sl fits cap pBox prime hu).2)).trans ?_
    exact height_bound_with_density (sqrt_nonneg _)
      (BrunLedger.price_height_decay true score_order α β)
      (BrunLedger.price_endpoint_word true checked (primePositiveWord_sound sl)
        (primeNegativeWord_sound sl lag_power))

#print axioms Method.sound_height

end OppermannP2.D9CoarseProfile
