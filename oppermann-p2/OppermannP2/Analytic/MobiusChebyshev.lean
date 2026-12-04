import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev endpoints from Möbius inversion and a directed Stirling interval. -/

namespace OppermannP2.MobiusChebyshev

open Finset Real Filter
open scoped Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 1000000

private theorem quotient_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ a ∈ Icc 1 n, ∑ b ∈ a.divisorsAntidiagonal, f b.1 b.2) =
      ∑ d ∈ Icc 1 n, ∑ q ∈ Icc 1 (n / d), f d q := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun u _ => ⟨u.2.1,u.2.2⟩) (fun v _ => ⟨v.1*v.2,(v.1,v.2)⟩) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨range, mem⟩ := Finset.mem_sigma.mp hu
    obtain ⟨prod, _⟩ := Nat.mem_divisorsAntidiagonal.mp mem
    obtain ⟨dne,qne⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal mem
    have dl : 0 < u.2.1 := Nat.pos_of_ne_zero dne
    have ql : 0 < u.2.2 := Nat.pos_of_ne_zero qne
    have above : u.2.1 * u.2.2 ≤ n := prod.trans_le (Finset.mem_Icc.mp range).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨dl, (Nat.le_mul_of_pos_right u.2.1 ql).trans above⟩,
      Finset.mem_Icc.mpr ⟨ql, (Nat.le_div_iff_mul_le dl).mpr (by rwa [Nat.mul_comm])⟩⟩
  · intro v hv
    obtain ⟨d,q⟩ := Finset.mem_sigma.mp hv
    have dl : 0 < v.1 := (Finset.mem_Icc.mp d).1
    have ql : 0 < v.2 := (Finset.mem_Icc.mp q).1
    have pp := Nat.mul_pos dl ql
    have up : v.1 * v.2 ≤ n := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le dl).mp (Finset.mem_Icc.mp q).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨pp,up⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,pp.ne'⟩⟩
  · rintro ⟨m,d,q⟩ hm
    obtain ⟨prod,_⟩ := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hm).2
    change d*q=m at prod
    subst m
    rfl
  · rintro ⟨d,q⟩ _
    rfl
  · rintro ⟨m,d,q⟩ _
    rfl

/-- Möbius inversion reduces a Chebyshev endpoint to logarithms of factorials. -/
theorem psi_eq_mobius_factorial (n : ℕ) : Chebyshev.psi (n:ℝ) =
    ∑ d ∈ Icc 1 n, (μ d : ℝ)*log (n/d).factorial := by
  have cut (k : ℕ) : Ioc 0 k = Icc 1 k := by ext x; simp [Nat.lt_iff_add_one_le]
  rw [Chebyshev.psi, Nat.floor_natCast, cut]
  calc
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ a.divisorsAntidiagonal, (μ b.1 : ℝ)*log b.2 := by
      apply sum_congr rfl
      intro i _
      rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
      simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
    _ = ∑ d ∈ Icc 1 n, ∑ q ∈ Icc 1 (n/d), (μ d : ℝ)*log q :=
      quotient_sum n (fun d q => (μ d : ℝ)*log q)
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [← Finset.mul_sum, ← cut, Real.sum_log_eq_log_factorial]

def mertens (n : ℕ) : ℤ := ∑ d ∈ Icc 1 n, μ d

/-- This floor-quotient recurrence avoids enumerating all inputs to `mertens`. -/
theorem mertens_top (n : ℕ) (hn : 1 ≤ n) : mertens n + (∑ d ∈ Icc 2 n, mertens (n/d)) = 1 := by
  have divOne : ∀ a : ℕ, (∑ b ∈ a.divisorsAntidiagonal, μ b.2) = (1 : ArithmeticFunction ℤ) a := by
    intro a
    rw [← ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.mul_apply]
    exact sum_congr rfl fun b hb => by
      simp [ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hb)]
  have lhs : (∑ a ∈ Icc 1 n, (1 : ArithmeticFunction ℤ) a) = 1 := by
    rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hn⟩)]
    · simp
    · intro a _ ha
      simp [ArithmeticFunction.one_apply_ne ha]
  simp_rw [←divOne] at lhs
  rw [quotient_sum n (fun _ q => μ q)] at lhs
  change (∑ d ∈ Icc 1 n, mertens (n/d)) = 1 at lhs
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hn (f := fun d => mertens (n/d))] at lhs
  have eq : Ioc 1 n = Icc 2 n := by ext x; simp [Nat.lt_iff_add_one_le]
  rwa [eq,Nat.div_one] at lhs

/-- A constant floor-quotient run contributes one difference of Mertens values. -/
theorem quotient_run {R : Type*} [Ring R] (f : ℕ → R) {n l r q : ℕ}
    (positive : 1 ≤ l) (order : l≤r) (lh : n/l=q) (rh : n/r=q) :
    (∑ d ∈ Icc l r, (μ d : R)*f (n/d)) = (↑(mertens r-mertens (l-1)):R)*f q := by
  have split : Icc 1 r = Icc 1 (l-1) ∪ Icc l r := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have disj : Disjoint (Icc 1 (l-1)) (Icc l r) :=
    Finset.disjoint_left.mpr (by simp only [Finset.mem_Icc]; omega)
  have difference : mertens r-mertens (l-1) = ∑ d ∈ Icc l r, μ d := by
    unfold mertens
    rw [split, Finset.sum_union disj]
    abel
  rw [difference, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have dl := (Finset.mem_Icc.mp hd).1
  have dr := (Finset.mem_Icc.mp hd).2
  have low := Nat.div_le_div_left (a:=n) dr (positive.trans dl)
  have high := Nat.div_le_div_left (a:=n) dl positive
  rw [rh] at low
  rw [lh] at high
  rw [le_antisymm high low]

/-- A certified prime factor suffices to check one Möbius word. -/
theorem moebius_mul_prime {p q : ℕ} (prime : p.Prime) :
    μ (p * q) = if p ∣ q then 0 else -μ q := by
  by_cases divides : p ∣ q
  · rw [ite_eq_left divides]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro sf
    apply prime.prime.not_unit
    apply sf p
    obtain ⟨k, rfl⟩ := divides
    exact ⟨k, by rw [Nat.mul_assoc]⟩
  · rw [ite_eq_right divides, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (prime.coprime_iff_not_dvd.mpr divides), ArithmeticFunction.moebius_apply_prime prime,
      neg_one_mul]

theorem mertens_succ (n : ℕ) : mertens (n+1) = mertens n + μ (n+1) := by
  have last : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold mertens
  rw [last, Finset.sum_insert (by simp), add_comm]

/-- The one-term Stirling interval for positive integral logarithms. -/
theorem stirling_log_interval {n : ℕ} (hn : 0 < n) :
    n*log n-n+log n/2+log (2*π)/2 ≤ log n.factorial ∧
    log n.factorial ≤ n*log n-n+log n/2+log (2*π)/2+1/(12*n) := by
  refine ⟨Stirling.le_log_factorial_stirling hn.ne', ?_⟩
  let f (k : ℕ) : ℝ := log (Stirling.stirlingSeq (k+1)) - 1/(12*(k+1))
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    have h := Stirling.log_stirlingSeq_sdiff_le (k+1)
    have eq : (1:ℝ)/(12*((k:ℝ)+1)*((k:ℝ)+2)) =
        1/(12*((k:ℝ)+1)) - 1/(12*((k:ℝ)+2)) := by field_simp; ring
    unfold f
    push_cast at h ⊢
    rw [show (k:ℝ)+1+1=(k:ℝ)+2 by ring] at h ⊢
    linarith only [h,eq]
  have converges : Tendsto f atTop (𝓝 (log (sqrt π))) := by
    have h := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
    have limLog := ((continuousAt_log (sqrt_pos.mpr pi_pos).ne').tendsto).comp h
    have inv : Tendsto (fun k : ℕ ↦ (1:ℝ)/(12*(k+1))) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ (1:ℝ)/(12*(k+1))) = fun k : ℕ => (1/12:ℝ)*((k:ℝ)+1)⁻¹ by
        funext k; rw [one_div,mul_inv_rev]; ring]
      have high : Tendsto (fun k : ℕ ↦ (k:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      simpa only [mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp high).const_mul (1/12:ℝ)
    simpa only [f,sub_zero,Function.comp_def] using limLog.sub inv
  have upper := mono.ge_of_tendsto converges (n-1)
  have atN : n-1+1=n := by omega
  simp only [f,atN,Nat.cast_sub (by omega : 1≤n),Nat.cast_one, sub_add_cancel] at upper
  rw [Stirling.log_stirlingSeq_formula] at upper
  rw [log_sqrt pi_pos.le, log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (n:ℝ)≠0),
    log_div (by positivity : (n:ℝ)≠0) (exp_ne_zero _),log_exp] at upper
  rw [log_mul (by norm_num : (2:ℝ)≠0) pi_ne_zero]
  linarith only [upper]

#print axioms psi_eq_mobius_factorial
#print axioms mertens_top
#print axioms quotient_run
#print axioms moebius_mul_prime
#print axioms mertens_succ
#print axioms stirling_log_interval

end OppermannP2.MobiusChebyshev
