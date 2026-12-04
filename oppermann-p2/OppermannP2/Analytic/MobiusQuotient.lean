import OppermannP2.Analytic.MobiusChebyshev

/-! Floor-quotient grouping for an exact Mertens recurrence. -/

namespace OppermannP2.MobiusChebyshev

open Finset

/-- The last point having the same floor quotient as `first`. -/
def quotientEnd (n first : ℕ) : ℕ := n/(n/first)

theorem quotientEnd_spec {n first : ℕ} (positive : 0 < first) (fit : first ≤ n) :
    first ≤ quotientEnd n first ∧ quotientEnd n first ≤ n ∧
      n / quotientEnd n first = n / first := by
  let q := n/first
  have qp : 0 < q := (Nat.le_div_iff_mul_le positive).mpr (by simpa using fit)
  have grow : first ≤ quotientEnd n first := (Nat.le_div_iff_mul_le qp).mpr (by
    simpa only [q,Nat.mul_comm] using Nat.div_mul_le_self n first)
  have positiveEnd := positive.trans_le grow
  refine ⟨grow,Nat.div_le_self ..,le_antisymm (Nat.div_le_div_left grow positive) ?_⟩
  apply (Nat.le_div_iff_mul_le positiveEnd).mpr
  simpa only [quotientEnd,q,Nat.mul_comm] using Nat.div_mul_le_self n (n/first)

theorem quotient_constant {n first last : ℕ} {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (positive : 0 < first) (same : n/last = n/first) :
    (∑ k ∈ Icc first last, f (n/k)) = (last+1-first) • f (n/first) := by
  have word (k : ℕ) (hk : k ∈ Icc first last) : n/k = n/first := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    exact le_antisymm (Nat.div_le_div_left lo positive)
      (same ▸ Nat.div_le_div_left hi (positive.trans_le lo))
  calc
    _ = ∑ _ ∈ Icc first last, f (n/first) := sum_congr rfl fun k hk => congrArg f (word k hk)
    _ = _ := by simp [Nat.card_Icc]

private theorem split_at {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    {first end_ top : ℕ} (ordered : first ≤ end_) (fit : end_ ≤ top) :
    (∑ i ∈ Icc first top, f i) = (∑ i ∈ Icc first end_, f i) + ∑ i ∈ Icc (end_+1) top, f i := by
  have cover : Icc first top = Icc first end_ ∪ Icc (end_+1) top := by
    ext i
    simp only [mem_Icc,mem_union]
    omega
  have separate : Disjoint (Icc first end_) (Icc (end_+1) top) := by
    rw [Finset.disjoint_left]
    simp only [mem_Icc]
    omega
  rw [cover,Finset.sum_union separate]

/-- Evaluate a floor-quotient sum with one multiplication per distinct quotient. -/
def quotientSum (n : ℕ) (f : ℕ → ℤ) (first fuel : ℕ) : ℤ :=
  match fuel with
  | 0 => 0
  | fuel+1 =>
    if n<first then 0 else
      let last := quotientEnd n first
      ((last+1-first:ℕ):ℤ) * f (n/first) + quotientSum n f (last+1) fuel

theorem quotientSum_eq (n : ℕ) (f : ℕ → ℤ) {first fuel : ℕ} (positive : 0 < first)
    (capacity : n+1-first ≤ fuel) :
    quotientSum n f first fuel = ∑ k ∈ Icc first n, f (n/k) := by
  induction fuel generalizing first with
  | zero =>
    have empty : first > n := by omega
    simp [quotientSum, Finset.Icc_eq_empty empty.not_ge]
  | succ fuel ih =>
    by_cases past : n<first
    · simp [quotientSum, past, Finset.Icc_eq_empty past.not_ge]
    have ⟨grow,fit,same⟩ := quotientEnd_spec positive (Nat.le_of_not_gt past)
    rw [quotientSum, ite_eq_right past, split_at (fun k => f (n/k)) grow fit]
    dsimp only
    have back := ih (first:=quotientEnd n first+1) (by omega) (by omega)
    rw [quotient_constant f positive same, back, nsmul_eq_mul]

/-- The recurrence on the quotient grid certifies all its values above the
checked direct prefix. Each recursive argument is a smaller quotient. -/
theorem mertens_on_quotients {n cap : ℕ} {read : ℕ → ℤ}
    (small : ∀ q ≤ cap, read q = mertens q)
    (recurrence : ∀ k, 0 < k → cap < n/k →
      read (n/k) + quotientSum (n/k) read 2 (n/k) = 1) :
    ∀ k, 0 < k → read (n/k) = mertens (n/k) := by
  intro k pk
  generalize value : n/k = q
  induction q using Nat.strong_induction_on generalizing k with
  | h q ih =>
    by_cases low : q ≤ cap
    · exact small q low
    have positive : 1 ≤ q := by omega
    have equation := recurrence k pk (by simpa only [value] using Nat.lt_of_not_ge low)
    rw [value, quotientSum_eq q read (by decide) (by omega)] at equation
    have below : (∑ d ∈ Icc 2 q, read (q/d)) = ∑ d ∈ Icc 2 q, mertens (q/d) := by
      apply sum_congr rfl
      intro d hd
      have h := (mem_Icc.mp hd).1
      have eq : n/(k*d) = q/d := by rw [← Nat.div_div_eq_div_mul, value]
      exact ih (q/d) (Nat.div_lt_self (by omega) (by omega)) (k*d) (by positivity) eq
    rw [below] at equation
    have target := mertens_top q positive
    linarith only [equation,target]

#print axioms quotientSum_eq
#print axioms mertens_on_quotients

end OppermannP2.MobiusChebyshev
