import OppermannP2.Analytic.EulerScoreLaw
import Mathlib.Data.List.Induction

/-! Cubic tests constrain every position of a selected sieve word,
including when adjacent primes have equal charges. -/

namespace OppermannP2.ScoreSievePhysicalSupport

open LegendreP2.NestedWeights Real

theorem prefix_budget {terminal charge : ℕ → ℤ} {budget : ℤ}
    {checked : Bool} {xs : List ℕ}
    (ordered : xs.Pairwise fun p q => charge q ≤ charge p)
    (nonneg : ∀ p ∈ xs, 0 ≤ charge p)
    (cubic : ∀ p ∈ xs, 3 * charge p ≤ terminal p)
    (first : ∀ p rest, xs = p :: rest → checked = false → 2 * charge p < budget)
    (acceptedWord : accepted (fun s p => s - charge p) (fun s p => terminal p < s)
      budget checked xs) :
    ∀ leftPart p rightPart, xs = leftPart ++ p :: rightPart →
      (leftPart.map charge).sum + 2 * charge p < budget := by
  induction xs generalizing budget checked with
  | nil => intro leftPart p rightPart split; simp at split
  | cons p ps ih =>
    obtain ⟨test, rest⟩ := acceptedWord
    obtain ⟨orderHead, orderTail⟩ := List.pairwise_cons.mp ordered
    have chargeHead := nonneg p List.mem_cons_self
    have cubicHead := cubic p List.mem_cons_self
    have firstTail (q : ℕ) (qs : List ℕ) (split : ps = q :: qs)
        (unchecked : (!checked) = false) : 2 * charge q < budget - charge p := by
      have nextCharge := orderHead q (by simp [split])
      have passed := test (by cases checked <;> simp_all)
      omega
    have tailBound := ih orderTail (fun q hq => nonneg q (List.mem_cons_of_mem _ hq))
      (fun q hq => cubic q (List.mem_cons_of_mem _ hq)) firstTail rest
    intro leftPart q rightPart split
    cases leftPart with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      simp only [List.map_nil, List.sum_nil, zero_add]
      cases checked with
      | false => exact first _ _ rfl rfl
      | true => have passed := test rfl; omega
    | cons r leftPart =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, split⟩ := split
      have bound := tailBound leftPart q rightPart split
      simp only [List.map_cons, List.sum_cons]
      omega

theorem charge_sum_lt {charge : ℕ → ℤ} {budget : ℤ} {xs : List ℕ}
    (budgetPos : 0 < budget) (nonneg : ∀ p ∈ xs, 0 ≤ charge p)
    (prefixBound : ∀ leftPart p rightPart, xs = leftPart ++ p :: rightPart →
      (leftPart.map charge).sum + 2 * charge p < budget) :
    (xs.map charge).sum < budget := by
  cases xs using List.reverseRecOn with
  | nil => simpa using budgetPos
  | append_singleton leftPart p =>
    have bound := prefixBound leftPart p [] rfl
    have last := nonneg p (by simp)
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    omega

private theorem log_product_le_charge {xs : List ℕ} (positive : ∀ p ∈ xs, 1 ≤ p) :
    log (xs.prod : ℝ) ≤ EulerScoreLaw.delta * ((xs.map EulerScoreLaw.charge).sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have primePos : (0 : ℝ) < p := by exact_mod_cast positive p List.mem_cons_self
    have tailPos : (0 : ℝ) < ps.prod := by
      exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun q hq =>
        positive q (List.mem_cons_of_mem _ hq))
    have logHead := (div_le_iff₀ (by norm_num : 0 < EulerScoreLaw.delta)).mp
      (EulerScoreLaw.log_le_charge p)
    have logTail := ih (fun q hq => positive q (List.mem_cons_of_mem _ hq))
    simp only [List.prod_cons, Nat.cast_mul, log_mul primePos.ne' tailPos.ne',
      List.map_cons, List.sum_cons, Int.cast_add]
    linarith only [logHead, logTail]

/-- Accepted words for the Euler law obey the physical modulus cutoff and
the quadratic prefix envelope from the original Rosser geometry. -/
theorem euler_support {terminal : ℕ → ℤ} {budget : ℤ} {checked : Bool} {xs : List ℕ}
    (budgetPos : 0 < budget) (oddFactors : ∀ p ∈ xs, 3 ≤ p)
    (ordered : xs.Pairwise (· ≥ ·))
    (choices : ∀ p ∈ xs, ∃ w > 0, (terminal p, w) ∈ EulerScoreLaw.law p)
    (first : ∀ p rest, xs = p :: rest → checked = false → 2 * EulerScoreLaw.charge p < budget)
    (acceptedWord : accepted (fun s p => s - EulerScoreLaw.charge p)
      (fun s p => terminal p < s) budget checked xs) :
    (xs.prod : ℝ) < exp (EulerScoreLaw.delta * (budget : ℝ)) ∧
    LegendreP2.NestedGeometry.envelope (exp (EulerScoreLaw.delta * (budget : ℝ))) 1 xs := by
  have nonneg (p : ℕ) (_ : p ∈ xs) : 0 ≤ EulerScoreLaw.charge p := Int.natCast_nonneg _
  have positive (p : ℕ) (mem : p ∈ xs) : 1 ≤ p := (by decide : 1 ≤ 3).trans (oddFactors p mem)
  have prefixBound := prefix_budget (ordered.imp fun h => EulerScoreLaw.charge_mono h)
    nonneg (fun p hp => by
      obtain ⟨w, hw, hmem⟩ := choices p hp
      exact EulerScoreLaw.terminal_support (oddFactors p hp) hmem hw) first acceptedWord
  have deltaPos : 0 < EulerScoreLaw.delta := by norm_num
  constructor
  · have sumBound : (((xs.map EulerScoreLaw.charge).sum : ℤ) : ℝ) < (budget : ℝ) := by
      exact_mod_cast charge_sum_lt budgetPos nonneg prefixBound
    have pos : (0 : ℝ) < xs.prod := by exact_mod_cast LegendreP2.NestedGeometry.prod_pos positive
    exact (log_lt_iff_lt_exp pos).mp ((log_product_le_charge positive).trans_lt
      (mul_lt_mul_of_pos_left sumBound deltaPos))
  · intro leftPart rightPart p split
    simp only [Nat.cast_one, one_mul]
    have primePos : (0 : ℝ) < p := by exact_mod_cast positive p (by simp [split])
    have prefixPos : (0 : ℝ) < leftPart.prod := by
      exact_mod_cast LegendreP2.NestedGeometry.prod_pos (fun q hq => positive q (by simp [split, hq]))
    have sumBound : (((leftPart.map EulerScoreLaw.charge).sum : ℤ) : ℝ) +
        2 * (EulerScoreLaw.charge p : ℝ) < (budget : ℝ) := by
      exact_mod_cast prefixBound leftPart p rightPart split
    have logPrefix := log_product_le_charge (xs := leftPart) (fun q hq => positive q (by simp [split, hq]))
    have logPrime := (div_le_iff₀ deltaPos).mp (EulerScoreLaw.log_le_charge p)
    apply ((log_lt_iff_lt_exp (mul_pos prefixPos (pow_pos primePos 2))).mp ?_).le
    rw [log_mul prefixPos.ne' (pow_pos primePos 2).ne', log_pow]
    norm_num only [Nat.cast_ofNat]
    have scaled := mul_lt_mul_of_pos_left sumBound deltaPos
    dsimp [EulerScoreLaw.delta] at logPrefix logPrime scaled ⊢
    linarith only [logPrefix, logPrime, scaled]

#print axioms prefix_budget
#print axioms charge_sum_lt
#print axioms euler_support

end OppermannP2.ScoreSievePhysicalSupport
