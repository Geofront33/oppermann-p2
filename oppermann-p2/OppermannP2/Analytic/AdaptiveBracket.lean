import LegendreP2.BlockSieve

/-! Pointwise Bonferroni brackets for the truncation orders chosen by
`dyadic_adaptive_model.hpp`. Each summand reads the corresponding level and
direction in the previous table. -/

namespace OppermannP2.AdaptiveBracket

open Finset LegendreP2 LegendreP2.BlockSieve

noncomputable section

def roughIndicator (P : Finset ℕ) (m : ℕ) : ℝ := by
  classical
  exact if Rough P m then 1 else 0

/-- The direction bit is 1 for an upper bracket and 0 for a lower bracket. -/
def direction (up : Bool) : ℝ := if up then 1 else -1

def childDirection (up : Bool) (i : ℕ) : Bool := if i % 2 = 0 then up else !up

theorem direction_child (up : Bool) (i : ℕ) :
    direction (childDirection up i) = direction up * (-1 : ℝ)^i := by
  have parity : (-1 : ℝ)^i = (-1 : ℝ)^(i % 2) := by
    conv_lhs => rw [← Nat.mod_add_div i 2]
    rw [pow_add, pow_mul]
    norm_num
  rw [parity]
  have bound := Nat.mod_lt i (by decide : 0 < 2)
  by_cases even : i % 2 = 0
  · cases up <;> simp [childDirection, direction, even]
  · have odd : i % 2 = 1 := by omega
    cases up <;> simp [childDirection, direction, odd]

/-- Fixing an order determines the direction for which its truncation is valid. -/
def validOrder (up : Bool) (order : ℕ) : Prop := up = (order % 2 == 0)

theorem direction_of_validOrder {up : Bool} {order : ℕ} (h : validOrder up order) :
    direction up = (-1 : ℝ)^order := by
  have eq : up = childDirection true order := by
    unfold validOrder at h
    rw [h]
    by_cases even : order % 2 = 0 <;> simp [childDirection, even]
  rw [eq, direction_child]
  simp [direction]

/-- Read one row of the previous table for each subset of the current prime block. -/
def update (B : Finset ℕ) (v : ℕ) (previous : Bool → ℕ → ℕ → ℝ)
    (up : Bool) (level order m : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ range (order+1), (-1 : ℝ)^i *
    ∑ S ∈ B.powersetCard i, if divisor S ∣ m then
      previous (childDirection up i) (level-i*v) (m/divisor S) else 0

private theorem member_bracket {P B S : Finset ℕ} {i m : ℕ}
    (disjoint : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p)
    (primeB : ∀ p ∈ B, Nat.Prime p) (member : S ∈ B.powersetCard i)
    (divides : divisor S ∣ m) : Rough P (m/divisor S) ↔ Rough P m := by
  have sub := (mem_powersetCard.mp member).1
  have positive : 0 < divisor S := prod_pos fun p hp => (primeB p (sub hp)).pos
  have rough : Rough P (divisor S) := by
    intro p hp
    have cop : Nat.Coprime p (divisor S) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes (primeP p hp) (primeB q (sub hq))).mpr
      intro eq
      exact disjoint_left.mp disjoint hp (eq ▸ sub hq)
    exact (primeP p hp).coprime_iff_not_dvd.mp cop
  have h := survives_mul (m := m) (d := 1) (by decide) positive primeP rough
  simpa only [one_mul, Survives, Nat.div_one, divides, true_and, and_true, one_dvd] using h

private theorem layer_eq_indicator {P B : Finset ℕ} {i m : ℕ}
    (disjoint : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p)
    (primeB : ∀ p ∈ B, Nat.Prime p) :
    (∑ S ∈ B.powersetCard i, if divisor S ∣ m then roughIndicator P (m/divisor S) else 0)
      = roughIndicator P m * primeSubsetCount B m i := by
  classical
  rw [primeSubsetCount, Finset.natCast_card_filter, mul_sum]
  apply sum_congr rfl
  intro S member
  by_cases divides : divisor S ∣ m
  · have h := member_bracket disjoint primeP primeB member divides
    simp only [divisor] at divides h
    simp [divisor, divides, roughIndicator, h]
  · simp [divisor, show ¬(∏ p ∈ S, p) ∣ m from divides]

private theorem rough_union_indicator {P B : Finset ℕ} {m : ℕ} :
    roughIndicator (P ∪ B) m = roughIndicator P m *
      (if (B.filter fun p => p ∣ m).card = 0 then 1 else 0) := by
  classical
  have hu : Rough (P ∪ B) m ↔ Rough P m ∧ Rough B m := by
    unfold Rough
    simp only [mem_union]
    aesop
  have hb : (B.filter fun p => p ∣ m).card = 0 ↔ Rough B m := by
    simp [Rough, filter_eq_empty_iff]
  by_cases hp : Rough P m <;> by_cases hb' : Rough B m <;>
    simp [roughIndicator, hu, hb, hp, hb']

/-- A legal order produces a pointwise bracket. The previous polynomial
only needs to have the indicated sign at the rows the order actually reads. -/
theorem update_sound {P B : Finset ℕ} {v level order m : ℕ} {up : Bool}
    {previous : Bool → ℕ → ℕ → ℝ}
    (disjoint : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p)
    (primeB : ∀ p ∈ B, Nat.Prime p) (legal : validOrder up order)
    (previous_sound : ∀ i ∈ range (order+1), ∀ S ∈ B.powersetCard i, divisor S ∣ m →
      0 ≤ direction (childDirection up i) *
        (previous (childDirection up i) (level-i*v) (m/divisor S) -
          roughIndicator P (m/divisor S))) :
    0 ≤ direction up * (update B v previous up level order m -
      roughIndicator (P ∪ B) m) := by
  classical
  let exactRow : Bool → ℕ → ℕ → ℝ := fun _ _ t => roughIndicator P t
  have better : direction up * update B v exactRow up level order m ≤
      direction up * update B v previous up level order m := by
    simp only [update, mul_sum, ← mul_assoc]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro S hs
    by_cases divides : divisor S ∣ m
    · simp only [ite_eq_left divides, exactRow]
      have h := previous_sound i hi S hs divides
      rw [direction_child, mul_sub, sub_nonneg] at h
      exact h
    · simp [divides]
  have count := primeSubsetCount_omitted_term B m order (B.card+1) primeB
    (by omega) (le_trans (card_filter_le _ _) (Nat.le_succ _))
  have pure : 0 ≤ direction up * (update B v exactRow up level order m -
      roughIndicator (P ∪ B) m) := by
    have massNonnegative : 0 ≤ roughIndicator P m := by
      unfold roughIndicator
      split_ifs <;> norm_num
    rw [direction_of_validOrder legal, rough_union_indicator]
    simp only [update, exactRow, layer_eq_indicator disjoint primeP primeB]
    have pull : ∀ i ∈ range (order+1),
        (-1 : ℝ)^i * (roughIndicator P m * primeSubsetCount B m i) =
          roughIndicator P m * ((-1 : ℝ)^i * primeSubsetCount B m i) := by
      intros
      ring
    rw [sum_congr rfl pull, ← mul_sum, ← mul_sub, mul_left_comm]
    exact mul_nonneg massNonnegative
      ((mul_nonneg (by positivity) (Nat.cast_nonneg _)).trans count)
  rw [mul_sub, sub_nonneg] at pure ⊢
  exact pure.trans better

/-- The sentinel order in a lower row represents the zero polynomial. -/
theorem zero_sound (P : Finset ℕ) (m : ℕ) :
    0 ≤ direction false * (0 - roughIndicator P m) := by
  classical
  by_cases hp : Rough P m <;> simp [direction, roughIndicator, hp]

end
end OppermannP2.AdaptiveBracket
