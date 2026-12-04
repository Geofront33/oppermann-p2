import OppermannP2.Analytic.WeightedMarkedRectangle

/-! Price square norms with their interval moments on the prime axis. -/

namespace OppermannP2.WeightedMarkedRectangle

open Finset Real BrunBudget WeightedAxisNorms
open LegendreP2.DyadicPrimeMass (Theta4)
open private prime_norm_words squared_coefficient_le from OppermannP2.Analytic.WeightedMarkedRectangle
open private eta from OppermannP2.Analytic.WeightedAxisNorms

def d7PrimeWord (tight : Bool) (i : ℕ) : ℕ :=
  if tight then fractionWord 989989 (690000*i) else primeWord i

theorem d7_tight_prime_norm_words (theta : Theta4) {i : ℕ} (hi : 47 ≤ i)
    {P : Finset ℕ} (box : P ⊆ Ico (2^i) (2*2^i)) (pr : ∀ p ∈ P, p.Prime)
    {w : ℕ → ℝ} (unit : ∀ p ∈ P, |w p| ≤ 1) :
    let L := ((2^i:ℕ):ℝ)
    let bound := 0.59 * value (d7PrimeWord true i) * L
    (∑ p ∈ P, lowSq L p * (w p)^2) ≤ 0.858*bound ∧
      (∑ p ∈ P, highSq L p * (w p)^2) ≤ bound := by
  intro L bound
  let c := (0.69:ℝ)*(i:ℝ)
  have cp : 0 < c := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  have lp : 0 < (2:ℕ)^i := by positivity
  have Lp : 0 < L := Nat.cast_pos.mpr lp
  have big : (4096:ℝ) ≤ L := by
    dsimp [L]
    exact_mod_cast ((by decide : 4096 ≤ (2:ℕ)^47).trans (Nat.pow_le_pow_right (by decide) hi))
  obtain ⟨low, high, _⟩ := of_counts lp box (α:=1/c) (β:=4*L*eta/c)
    (by positivity) (by unfold eta; positivity)
    (fun _ _ ha hab hb => prime_local_count theta hi pr ha hab hb)
  have word : (989989:ℝ)/((690000*i:ℕ):ℝ) ≤ value (d7PrimeWord true i) :=
    fractionWord_sound 989989 (690000*i) (by omega)
  have constant : 0.59*((989989:ℝ)/((690000*i:ℕ):ℝ)) = (0.58409351:ℝ)/c := by
    dsimp [c]
    push_cast
    field_simp
    ring
  have priced : (0.58409351:ℝ)/c*L ≤ bound := by
    rw [←constant]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left word (by norm_num)) Lp.le
  have lowCap : 1/c*(L/2+1)+4*L*eta/c ≤ 0.858*((0.58409351:ℝ)/c*L) := by
    apply (mul_le_mul_iff_of_pos_right cp).mp
    field_simp [cp.ne']
    norm_num [eta]
    linarith only [big]
  have highCap : 1/c*(7/12*L)+4*L*eta/c ≤ (0.58409351:ℝ)/c*L := by
    apply (mul_le_mul_iff_of_pos_right cp).mp
    field_simp [cp.ne']
    norm_num [eta]
  exact ⟨(squared_coefficient_le (fun _ _ => sq_nonneg _) unit).trans
    (low.trans (lowCap.trans (mul_le_mul_of_nonneg_left priced (by norm_num)))),
    (squared_coefficient_le (fun _ _ => sq_nonneg _) unit).trans
    (high.trans (highCap.trans priced))⟩

theorem d7_prime_norm_words (tight : Bool) (theta : Theta4) {i : ℕ} (hi : 47 ≤ i)
    {P : Finset ℕ} (box : P ⊆ Ico (2^i) (2*2^i)) (pr : ∀ p ∈ P, p.Prime)
    {w : ℕ → ℝ} (unit : ∀ p ∈ P, |w p| ≤ 1) :
    let L := ((2^i:ℕ):ℝ)
    let bound := 0.59 * value (d7PrimeWord tight i) * L
    (∑ p ∈ P, lowSq L p * (w p)^2) ≤ bound ∧
      (∑ p ∈ P, highSq L p * (w p)^2) ≤ bound := by
  cases tight
  · exact prime_norm_words theta hi box pr unit
  · intro L bound
    obtain ⟨low, high⟩ := d7_tight_prime_norm_words theta hi box pr unit
    have nonneg : 0≤bound := by dsimp [bound,value,L]; positivity
    exact ⟨low.trans (mul_le_of_le_one_left nonneg (by norm_num)),high⟩

def d7LowFactor (separate : Bool) : ℝ := if separate then 0.858 else 1

theorem d7LowFactor_nonnegative (separate : Bool) : 0 ≤ d7LowFactor separate := by
  cases separate <;> norm_num [d7LowFactor]

theorem d7_mode_prime_norm_words (tight separate : Bool) (theta : Theta4) {i : ℕ} (hi : 47 ≤ i)
    {P : Finset ℕ} (box : P ⊆ Ico (2^i) (2*2^i)) (pr : ∀ p ∈ P, p.Prime)
    {w : ℕ → ℝ} (unit : ∀ p ∈ P, |w p| ≤ 1) :
    let L := ((2^i:ℕ):ℝ)
    let bound := 0.59*value (d7PrimeWord (tight || separate) i)
    (∑ p ∈ P, lowSq L p * (w p)^2) ≤ (d7LowFactor separate*bound)*L ∧
      (∑ p ∈ P, highSq L p * (w p)^2) ≤ bound*L := by
  cases separate
  · simpa only [d7LowFactor,Bool.false_eq_true,ite_false,Bool.or_false,one_mul] using
      (d7_prime_norm_words tight theta hi box pr unit)
  · simpa only [d7LowFactor,ite_true,Bool.or_true,mul_assoc] using
      (d7_tight_prime_norm_words theta hi box pr unit)

#print axioms d7_tight_prime_norm_words
#print axioms d7_prime_norm_words
#print axioms d7_mode_prime_norm_words

end OppermannP2.WeightedMarkedRectangle
