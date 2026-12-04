import OppermannP2.Analytic.MobiusQuotient
import Batteries.Tactic.OpenPrivate

/-! Cancel the large Mertens arguments before evaluating a Chebyshev endpoint. -/

namespace OppermannP2.MobiusChebyshev

open Real Finset ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius
open private OppermannP2.MobiusChebyshev.quotient_sum from OppermannP2.Analytic.MobiusChebyshev

private theorem log_Icc_eq_factorial (n : ℕ) :
    (∑ q ∈ Icc 1 n, Real.log q) = Real.log n.factorial := by
  have sets : Icc 1 n = Ioc 0 n := by ext; simp [Nat.lt_iff_add_one_le]
  rw [sets,Real.sum_log_eq_log_factorial]

theorem psi_eq_mertens_log (n : ℕ) : psi (n:ℝ) =
    ∑ q ∈ Icc 1 n, (mertens (n/q):ℝ)*Real.log q := by
  rw [psi_eq_mobius_factorial]
  simp_rw [← log_Icc_eq_factorial, Finset.mul_sum]
  rw [← OppermannP2.MobiusChebyshev.quotient_sum n (fun d q => (μ d:ℝ)*Real.log q)]
  calc
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ a.divisorsAntidiagonal, (μ b.2:ℝ)*Real.log b.1 := by
      apply sum_congr rfl
      intro a _
      exact (Nat.sum_divisorsAntidiagonal (fun d q => (μ d:ℝ)*Real.log q)).trans
        (Nat.sum_divisorsAntidiagonal' (fun q d => (μ d:ℝ)*Real.log q)).symm
    _ = _ := by
      rw [OppermannP2.MobiusChebyshev.quotient_sum n (fun q d => (μ d:ℝ)*Real.log q)]
      simp only [mertens,Int.cast_sum,Finset.sum_mul]

theorem sum_cut {A : Type*} [AddCommMonoid A] (f : ℕ → A) {cut n : ℕ} (fit : cut ≤ n) :
    (∑ i ∈ Icc 1 n, f i) = (∑ i ∈ Icc 1 cut, f i) + ∑ i ∈ Icc (cut+1) n, f i := by
  have sets : Icc 1 n = Icc 1 cut ∪ Icc (cut+1) n := by
    ext i
    simp only [mem_Icc,mem_union]
    omega
  have separate : Disjoint (Icc 1 cut) (Icc (cut+1) n) :=
    disjoint_left.mpr (by simp only [mem_Icc]; omega)
  rw [sets,Finset.sum_union separate]

private theorem small_mangoldt_sum (n cut : ℕ) :
    (∑ q ∈ Icc 1 cut, (mertens (n/q):ℝ)*Real.log q) =
      ∑ k ∈ Icc 1 cut, Λ k*(∑ d ∈ Icc 1 (cut/k), (mertens ((n/k)/d):ℝ)) := by
  calc
    _ = ∑ q ∈ Icc 1 cut, ∑ b ∈ q.divisorsAntidiagonal,
        Λ b.1*(mertens (n/(b.1*b.2)):ℝ) := by
      apply sum_congr rfl
      intro q _
      calc
        _ = ∑ b ∈ q.divisorsAntidiagonal, Λ b.1*(mertens (n/q):ℝ) := by
          rw [← Finset.sum_mul,Nat.sum_divisorsAntidiagonal (fun d _ => Λ d),vonMangoldt_sum,mul_comm]
        _ = _ := by
          apply sum_congr rfl
          intro b hb
          rw [(Nat.mem_divisorsAntidiagonal.mp hb).1]
    _ = ∑ k ∈ Icc 1 cut, ∑ d ∈ Icc 1 (cut/k), Λ k*(mertens (n/(k*d)):ℝ) :=
      OppermannP2.MobiusChebyshev.quotient_sum cut (fun k d => Λ k*(mertens (n/(k*d)):ℝ))
    _ = _ := by
      simp only [Nat.div_div_eq_div_mul, Finset.mul_sum]

private theorem mertens_sum_one {n : ℕ} (positive : 1 ≤ n) :
    (∑ d ∈ Icc 1 n, mertens (n/d)) = 1 := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc positive (f:=fun d => mertens (n/d)), Nat.div_one]
  have sets : Ioc 1 n=Icc 2 n := by ext; simp [Nat.lt_iff_add_one_le]
  rw [sets]
  exact mertens_top n positive

/-- After removing the first `cut` terms, every remaining Mertens argument is
at most `n/(cut+1)`. A second short sum has one term for each prime power
below `cut`. -/
theorem psi_eq_cut_mertens (n cut : ℕ) (fit : cut ≤ n) : psi (n:ℝ) =
    (∑ q ∈ Icc (cut+1) n, (mertens (n/q):ℝ)*Real.log q) +
      ∑ k ∈ Icc 1 cut, Λ k*(1-(∑ d ∈ Icc (cut/k+1) (n/k), mertens ((n/k)/d):ℤ):ℝ) := by
  rw [psi_eq_mertens_log,sum_cut _ fit,small_mangoldt_sum,add_comm]
  congr 1
  apply sum_congr rfl
  intro k hk
  have kpos : 0 < k := (mem_Icc.mp hk).1
  have kn : k ≤ n := (mem_Icc.mp hk).2.trans fit
  have np : 1 ≤ n/k := (Nat.le_div_iff_mul_le kpos).mpr (by simpa using kn)
  have cutFit : cut/k≤n/k := Nat.div_le_div_right fit
  have sum := mertens_sum_one np
  rw [sum_cut (fun d => mertens ((n/k)/d)) cutFit] at sum
  simp only [← Int.cast_sum]
  have h := congrArg (fun z : ℤ => (z:ℝ)) (eq_sub_of_add_eq sum)
  simp only [Int.cast_sub, Int.cast_one] at h
  exact congrArg (fun x : ℝ => Λ k*x) h

#print axioms psi_eq_cut_mertens

end OppermannP2.MobiusChebyshev
