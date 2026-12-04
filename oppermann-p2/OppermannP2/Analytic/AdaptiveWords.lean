import OppermannP2.Analytic.AdaptiveSupport
import Mathlib.Algebra.Order.Floor.Div

/-! Integer arithmetic for one row of the adaptive D9 certificate. The
score update uses (2^{48}) units, thirty-two times the D9 output scale. -/

namespace OppermannP2.AdaptiveWords

open Finset AdaptiveBracket AdaptiveSupport
open LegendreP2.BlockSieve

abbrev unit : ℕ := 2^48

noncomputable def value (x : ℕ) : ℝ := (x : ℝ)/unit

/-- Support profiles are stored in D9 units, even when their multiplier
is stored at the larger reciprocal-coefficient scale. -/
noncomputable def profileValue (x : ℕ) : ℝ := (x : ℝ)/(2:ℝ)^43

/-- Outward multiplication of two words at the Rosser scale. -/
def mulWord (x y : ℕ) : ℕ := (x*y) ⌈/⌉ unit

private theorem unit_pos : (0 : ℝ) < unit := by norm_num [unit]

private theorem value_nonneg (x : ℕ) : 0 ≤ value x :=
  div_nonneg (Nat.cast_nonneg x) unit_pos.le

private theorem value_add (x y : ℕ) : value (x+y) = value x + value y := by
  simp only [value, Nat.cast_add, add_div]

theorem mulWord_sound (x y : ℕ) : value x * value y ≤ value (mulWord x y) := by
  have h := (ceilDiv_le_iff_le_mul (show 0 < unit by decide)).mp
    (le_refl (mulWord x y))
  unfold value
  have hR : (x : ℝ)*y ≤ (unit : ℝ)*mulWord x y := by exact_mod_cast h
  apply (le_div_iff₀ unit_pos).mpr
  calc
    _ = ((x : ℝ)*y)/(unit : ℝ) := by field_simp
    _ ≤ _ := (div_le_iff₀ unit_pos).mpr (by simpa only [mul_comm] using hR)

/-- Sum the rounded products at the levels required by the chosen order. -/
def rowWord (coefficient : ℕ → ℕ) (rows : Bool → ℕ → ℕ)
    (v : ℕ) (up : Bool) (level order : ℕ) : ℕ :=
  ∑ i ∈ range (order+1), mulWord (coefficient i) (rows (childDirection up i) (level-i*v))

private theorem rowWord_sound (coefficient : ℕ → ℕ) (rows : Bool → ℕ → ℕ)
    (v : ℕ) (up : Bool) (level order : ℕ) :
    (∑ i ∈ range (order+1), value (coefficient i) * value (rows (childDirection up i) (level-i*v))) ≤
      value (rowWord coefficient rows v up level order) := by
  conv_rhs => unfold value rowWord
  simp only [Nat.cast_sum, sum_div]
  exact sum_le_sum fun _ _ => mulWord_sound _ _

private theorem profileValue_eq (x : ℕ) : profileValue x = 32 * value x := by
  norm_num [profileValue, value, unit]
  ring

/-- Read a relative error at the D9 scale by rounding its 48-bit word upwards. -/
theorem error_to_profile (word : ℕ) : value word ≤ profileValue (word ⌈/⌉ 32) := by
  rw [profileValue_eq]
  have upper := (ceilDiv_le_iff_le_mul (show (0:ℕ) < 32 by decide)).mp
    (le_refl (word ⌈/⌉ 32))
  have bound : (word:ℝ) ≤ 32*((word ⌈/⌉ 32:ℕ):ℝ) := by exact_mod_cast upper
  unfold value
  calc
    _ ≤ (32*((word ⌈/⌉ 32:ℕ):ℝ))/(unit:ℝ) := div_le_div_of_nonneg_right bound unit_pos.le
    _ = _ := by ring

private theorem rowProfileWord_sound (coefficient : ℕ → ℕ) (rows : Bool → ℕ → ℕ)
    (v : ℕ) (up : Bool) (level order : ℕ) :
    (∑ i ∈ range (order+1), value (coefficient i) * profileValue (rows (childDirection up i) (level-i*v))) ≤
      profileValue (rowWord coefficient rows v up level order) := by
  simp only [profileValue_eq]
  have sum_eq : (∑ i ∈ range (order+1), value (coefficient i) * (32 * value (rows (childDirection up i) (level-i*v)))) =
      32 * ∑ i ∈ range (order+1), value (coefficient i) * value (rows (childDirection up i) (level-i*v)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [sum_eq]
  exact mul_le_mul_of_nonneg_left (rowWord_sound ..) (by norm_num)

/-- Relative defect word for a legal truncation. -/
def errorWord (coefficient : ℕ → ℕ) (rows : Bool → ℕ → ℕ) (rho failure v : ℕ)
    (up : Bool) (level order : ℕ) : ℕ :=
  mulWord (rowWord coefficient rows v up level order + failure) rho

theorem errorWord_sound {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (disjoint : Disjoint P B) (primeP : ∀ p ∈ P, Nat.Prime p) (primeB : ∀ p ∈ B, Nat.Prime p)
    (legal : validOrder up order) (old : Brackets P previous)
    (coefficient : ℕ → ℕ) (rows : Bool → ℕ → ℕ) (rho failure : ℕ)
    (coefficient_bound : ∀ i ∈ range (order+1), coeff B i ≤ value (coefficient i))
    (rho_bound : (V B)⁻¹ ≤ value rho)
    (failure_bound : (-1 : ℝ)^order * (partialSum B order-V B) ≤ value failure)
    (prior : ∀ b j, direction b * (harmonic (previous b j)-V P) ≤ V P * value (rows b j)) :
    direction up * (harmonic (updateSupport B v previous up level order)-V (P ∪ B)) ≤
      V (P ∪ B) * value (errorWord coefficient rows rho failure v up level order) := by
  let e (b : Bool) (j : ℕ) := value (rows b j)
  have real_error := harmonic_error_of_failure (v := v) (level := level)
    disjoint primeP primeB legal (fun b j T ht => (old.supported b j T ht).1) e failure_bound prior
  apply real_error.trans
  apply mul_le_mul_of_nonneg_left _ (V_pos (fun p hp =>
    (mem_union.mp hp).elim (primeP p) (primeB p))).le
  have total :
      (∑ i ∈ range (order+1), coeff B i * e (childDirection up i) (level-i*v)) ≤
        value (rowWord coefficient rows v up level order) :=
    (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (coefficient_bound i hi)
      (value_nonneg _))).trans (rowWord_sound ..)
  unfold errorWord
  rw [div_eq_mul_inv]
  apply le_trans _ (mulWord_sound _ _)
  apply mul_le_mul _ rho_bound (inv_nonneg.mpr (V_pos primeB).le) (value_nonneg _)
  rw [value_add]
  exact add_le_add total le_rfl

/-- The integer update for the support profiles uses the same rounded sum
of products, with nonnegative per-prime weights. -/
theorem supportWord_sound {P B : Finset ℕ} {v level order : ℕ} {up : Bool}
    {previous : Bool → ℕ → Finset (Finset ℕ)}
    (disjoint : Disjoint P B) (scoreB : ∀ p ∈ B, LegendreP2.CompletePrimes.score p = v)
    (old : Brackets P previous)
    {weight base : ℕ → ℝ} (weight_nonneg : ∀ p, 0 ≤ weight p) (base_nonneg : ∀ j, 0 ≤ base j)
    (coefficient : ℕ → ℕ) (profile : Bool → ℕ → ℕ)
    (coefficient_bound : ∀ i ∈ range (order+1), totalWeight weight (B.powersetCard i) ≤ value (coefficient i))
    (old_bound : ∀ b j, profileWeight weight base j (previous b j) ≤ profileValue (profile b j)) :
    profileWeight weight base level (updateSupport B v previous up level order) ≤
      profileValue (rowWord coefficient profile v up level order) :=
  (profile_update_le disjoint scoreB (fun b j T ht => (old.supported b j T ht).1) weight_nonneg base_nonneg
    (fun i => value (coefficient i)) (fun b j => profileValue (profile b j)) coefficient_bound old_bound).trans
    (rowProfileWord_sound ..)

/-- Read the density bound of an actual modulus box from its certified profile word. -/
theorem densityWord_sound {support : Finset (Finset ℕ)} {j B k : ℕ} {μ : ℝ}
    (hk : k ≤ B) (level : j ≤ 4*B) (hμ : 0 ≤ μ)
    (prime : ∀ S ∈ support, ∀ p ∈ S, Nat.Prime p)
    (score : ∀ S ∈ support, ∑ p ∈ S, LegendreP2.CompletePrimes.score p ≤ j)
    (D : Finset ℕ) (sub : D ⊆ support.image divisor)
    (box : ∀ d ∈ D, 2^(B-k) ≤ d ∧ d < 2^(B-k+1)) (word : ℕ)
    (certified : profileWeight (fun p => (p : ℝ)⁻¹ * (2 : ℝ)^(-μ*DeficitSupport.primeDeficit p))
      (DeficitSupport.slackPrice μ k) j support ≤ profileValue word) :
    (D.card : ℝ)/(2:ℝ)^(B-k : ℕ) ≤ (2:ℝ)^(4*μ*k) * profileValue word :=
  (density_le_row hk level hμ prime score D sub box).trans
    (mul_le_mul_of_nonneg_left certified (by positivity))

end OppermannP2.AdaptiveWords
