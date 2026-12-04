import OppermannP2.Analytic.ButheTransfer
import OppermannP2.Analytic.ExplicitChebyshevButheChunk

namespace OppermannP2.ButheTransfer

open Real Chebyshev ArithmeticFunction
open OppermannP2.ExplicitChebyshevButhe
open private q lnLo lnHi lo_ln hi_ln log_dyadic_lower log_dyadic_upper
  difference_le_nat_sub from OppermannP2.Analytic.ExplicitChebyshevSmall

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev den : ℕ := gridPrecision * q

private def base (n : ℕ) : ℕ := if IsPrimePow n then n.minFac else 1

private theorem base_pos (n : ℕ) : 0 < base n := by
  unfold base
  split
  · exact Nat.minFac_pos n
  · decide

private theorem log_base (n : ℕ) : ArithmeticFunction.vonMangoldt n = Real.log (base n) := by
  by_cases hp : IsPrimePow n <;> simp [base, ArithmeticFunction.vonMangoldt_apply, hp]

private theorem psi_step (n : ℕ) :
    psi ((n + 1 : ℕ) : ℝ) = psi (n : ℝ) + Real.log (base (n + 1)) := by
  simp only [psi, Nat.floor_natCast, ← log_base]
  have sets : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
    ext v
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [sets, Finset.sum_insert (by simp), add_comm]

private abbrev GridCheck (b j : ℕ) : Prop :=
  b = 1 ∨ (b.log2 ≤ 24 ∧ j < gridPrecision ∧
    gridAt j ≤ normalized b b.log2 ∧ normalized b b.log2 < gridAt (j + 1))

private def lowerIncr (b j : ℕ) : ℕ :=
  if b = 1 then 0 else lnLo * (b.log2 * gridPrecision + j)

private def upperIncr (b j : ℕ) : ℕ :=
  if b = 1 then 0 else lnHi * (b.log2 * gridPrecision + j + 1)

private theorem log_bounds {b j : ℕ} (bp : 0 < b) (valid : GridCheck b j) :
    (lowerIncr b j : ℝ) / den ≤ Real.log b ∧ Real.log b ≤ (upperIncr b j : ℝ) / den := by
  by_cases one : b = 1
  · subst b
    norm_num [lowerIncr, upperIncr]
  · obtain ⟨he, hj, hlo, hhi⟩ := valid.resolve_left one
    let k := b.log2 * gridPrecision + j
    have powers : 2 ^ k ≤ b ^ gridPrecision ∧ b ^ gridPrecision < 2 ^ (k + 1) :=
      powers_of_grid he hj hlo hhi
    have low := log_dyadic_lower bp powers.1
    have high := log_dyadic_upper bp powers.2.le
    have dl := mul_le_mul_of_nonneg_left lo_ln (Nat.cast_nonneg (α := ℝ) k)
    have dh := mul_le_mul_of_nonneg_left hi_ln (Nat.cast_nonneg (α := ℝ) (k + 1))
    rw [lowerIncr, upperIncr, if_neg one, if_neg one]
    change ((lnLo * k : ℕ) : ℝ) / den ≤ Real.log b ∧
      Real.log b ≤ ((lnHi * (k + 1) : ℕ) : ℝ) / den
    norm_num [den, gridPrecision, lnLo, lnHi, q] at low high dl dh ⊢
    exact ⟨by linarith only [low, dl], by linarith only [high, dh]⟩

private abbrev Budget (n w : ℕ) : Prop :=
  10000 * w ^ 2 ≤ 6561 * n * den ^ 2

private theorem budget_sound {n w : ℕ} (ok : Budget n w) :
    (w : ℝ) / den ≤ 0.81 * sqrt n := by
  have dd : (0 : ℝ) < den := by norm_num [den, gridPrecision, q]
  have scaled : 10000 * (w : ℝ) ^ 2 ≤ 6561 * (n : ℝ) * (den : ℝ) ^ 2 := by exact_mod_cast ok
  have root : (100 : ℝ) * w ≤ 81 * (sqrt n * den) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    calc
      _ = 10000 * (w : ℝ) ^ 2 := by ring
      _ ≤ _ := scaled
      _ = _ := by rw [mul_pow (81 : ℝ), mul_pow (sqrt n), sq_sqrt (by positivity)]; ring
  apply (div_le_iff₀ dd).mpr
  apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 100)).mp
  calc
    _ ≤ _ := root
    _ = _ := by ring

private abbrev Bounds (n lo hi : ℕ) : Prop :=
  (lo : ℝ) / den ≤ psi (n : ℝ) ∧ psi (n : ℝ) ≤ (hi : ℝ) / den

private theorem advance {n lo hi j : ℕ} (bounds : Bounds n lo hi) (logs : GridCheck (base (n+1)) j) :
    Bounds (n + 1) (lo + lowerIncr (base (n+1)) j) (hi + upperIncr (base (n+1)) j) := by
  have b := log_bounds (base_pos _) logs
  unfold Bounds
  rw [psi_step, Nat.cast_add, Nat.cast_add, add_div, add_div]
  exact ⟨add_le_add bounds.1 b.1, add_le_add bounds.2 b.2⟩

private abbrev Budgets (n lo hi : ℕ) : Prop :=
  Budget (n + 1) (den * (n + 1) - lo) ∧ Budget n (hi - den * n)

private theorem cell {n lo hi : ℕ} {x : ℝ} (hx : 100 ≤ x) (xl : (n : ℝ) ≤ x)
    (xu : x < ((n + 1 : ℕ) : ℝ)) (bounds : Bounds n lo hi) (ok : Budgets n lo hi) :
    |x - psi x| ≤ 0.81 * sqrt x := by
  have x0 : 0 ≤ x := by linarith only [hx]
  have fl : ⌊x⌋₊ = n :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt x0).mpr xu)) ((Nat.le_floor_iff x0).mpr xl)
  rw [psi_eq_psi_coe_floor, fl]
  have dd : (0 : ℝ) < den := by norm_num [den, gridPrecision, q]
  have upper : ((n + 1 : ℕ) : ℝ) - psi n ≤ 0.81 * sqrt (n + 1 : ℕ) := by
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) - (lo : ℝ) / den := sub_le_sub_left bounds.1 _
      _ = ((↑(den * (n + 1) : ℕ) : ℝ) - lo) / den := by push_cast; field_simp
      _ ≤ ((den * (n + 1) - lo : ℕ) : ℝ) / den :=
        div_le_div_of_nonneg_right (difference_le_nat_sub _ _) dd.le
      _ ≤ _ := budget_sound ok.1
  have lower : psi n - (n : ℝ) ≤ 0.81 * sqrt n := by
    calc
      _ ≤ (hi : ℝ) / den - (n : ℝ) := sub_le_sub_right bounds.2 _
      _ = ((hi : ℝ) - ↑(den * n : ℕ)) / den := by push_cast; field_simp
      _ ≤ ((hi - den * n : ℕ) : ℝ) / den :=
        div_le_div_of_nonneg_right (difference_le_nat_sub _ _) dd.le
      _ ≤ _ := budget_sound ok.2
  rw [abs_le]
  constructor
  · have mono := mul_le_mul_of_nonneg_left (sqrt_le_sqrt xl) (by norm_num : (0:ℝ) ≤ 0.81)
    linarith only [lower, xl, mono]
  · have mono := sub_sqrt_mono (by norm_num : (0.81:ℝ) ≤ 2) (by linarith only [hx]) xu.le
    linarith only [upper, mono]

private def replay (n lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | j :: rest =>
      decide ((100 ≤ n → Budgets n lo hi) ∧ GridCheck (base (n+1)) j) &&
      replay (n + 1) (lo + lowerIncr (base (n+1)) j) (hi + upperIncr (base (n+1)) j) rest

private theorem replay_sound {data : List ℕ} {n lo hi : ℕ} {x : ℝ} (hx : 100 ≤ x)
    (bounds : Bounds n lo hi) (ok : replay n lo hi data = true)
    (xl : (n : ℝ) ≤ x) (xu : x < ((n + data.length : ℕ) : ℝ)) :
    |x - psi x| ≤ 0.81 * sqrt x := by
  induction data generalizing n lo hi with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at xu
    exact False.elim (not_lt_of_ge xl xu)
  | cons j rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨budget, logs⟩ := of_decide_eq_true head
    by_cases inside : x < ((n + 1 : ℕ) : ℝ)
    · have n100 : 100 ≤ n := by
        by_contra! no
        have t : ((n+1:ℕ) : ℝ) ≤ 100 := by exact_mod_cast (Nat.succ_le_of_lt no)
        linarith only [t, hx, inside]
      exact cell hx xl inside bounds (budget n100)
    · apply ih (advance bounds logs) tail (le_of_not_gt inside)
      simpa only [List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm rest.length 1] using xu

private abbrev ceiling : ℕ := 8192

open Lean Elab Term in
elab "buthePsiRows%" : term => do
  let mut entries : Array ℕ := #[]
  for n in [2:ceiling + 1] do
    let b := base n
    entries := entries.push (if b = 1 then 0 else proposeGridBin (normalized b b.log2))
  return toExpr entries.toList

private noncomputable def rows : List ℕ := buthePsiRows%

private theorem rows_length : rows.length = ceiling - 1 := by decide +kernel
private theorem replay_checked : replay 1 0 0 rows = true := by decide +kernel

/-- The first direct portion of the absolute `0.81 √x` bound for ψ. -/
theorem psiBand_direct_8191 : PsiBand 8191 0.81 := by
  intro x hx hi
  have start : Bounds 1 0 0 := by norm_num [Bounds]
  apply replay_sound hx start replay_checked (by simpa using (show (1:ℝ) ≤ x by linarith only [hx]))
  rw [rows_length]
  norm_num [ceiling]
  linarith only [hi]

#print axioms psiBand_direct_8191

end OppermannP2.ButheTransfer
