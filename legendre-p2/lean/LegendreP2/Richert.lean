module

public import LegendreP2.FiniteTriangle
public import LegendreP2.Weight

@[expose] public section

namespace LegendreP2.Richert
open FiniteTriangle
noncomputable section

/-- Cut off the negative charges from primes at or above y. -/
def unitCharge (y : ℝ) (p : ℕ) := max 0 (1-Real.log p/Real.log y)
def charges (y : ℝ) (m : ℕ) := ∑ p ∈ m.primeFactors, unitCharge y p
def rough (n : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (WindowMass.interval n).filter (fun m => ∀ p ∈ m.primeFactors, z ≤ (p:ℝ))

theorem squarefree_charge {m : ℕ} (hs : Squarefree m) (y : ℝ) :
    (m.primeFactorsList.length:ℝ) - Real.log m/Real.log y ≤ charges y m := by
  have hc : m.primeFactors.card = m.primeFactorsList.length := by
    change m.primeFactorsList.toFinset.card = _
    exact List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have hlog : (∑ p ∈ m.primeFactors, Real.log (p:ℝ)) = Real.log m := by
    rw [← Real.log_prod (fun p h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)]
    rw [←Finset.prod_natCast _ (fun p : ℕ => p), Nat.prod_primeFactors_of_squarefree hs]
  have h := Finset.sum_le_sum (s := m.primeFactors) (fun p _ => le_max_right (0:ℝ) (1-Real.log (p:ℝ)/Real.log y))
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hlog] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hc, charges, unitCharge] using h

/-- Positivity after the explicit square loss forces a prime or semiprime in the
    open interval. Here the weight is the first volume's peak-two triangle. -/
theorem inSquare_of_margin {n : ℕ} {z y X : ℝ} (hn : 1 ≤ n) (hz : 1 < z) (hy : 1 < y)
    (htop : ((n^2+2*n:ℕ):ℝ) ≤ X) (hlam : 3-Real.log X/Real.log y ≤ 1)
    (margin : let S := rough n z
      2*(2*(n:ℝ)/(z-1)+2*((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)) <
      (3-Real.log X/Real.log y)*(∑ m ∈ S, g n m) - ∑ m ∈ S, g n m*charges y m) :
    InSquare n := by
  classical
  let S := rough n z
  let bad := S.filter (fun m => ¬Squarefree m)
  let lam := 3-Real.log X/Real.log y
  have inI {m : ℕ} (hm : m ∈ S) : n^2 < m ∧ m < (n+1)^2 :=
    Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
  have hwt (m : ℕ) : 0 ≤ g n m ∧ g n m ≤ 2 := by
    rw [g_eq_manuscript]
    have h : 0 ≤ 2*|(m:ℝ)-center n|/H n := by unfold H; positivity
    constructor
    · positivity
    · have := max_le (by norm_num : (0:ℝ) ≤ 1) (show 1-2*|(m:ℝ)-center n|/H n ≤ 1 by linarith)
      linarith
  have count := SquareLoss.rough_nonsquarefree_card hz bad
    (fun m h => inI (Finset.mem_filter.mp h).1) (by
      intro m hm p hp hd
      have hmem := (Finset.mem_filter.mp hm).1
      exact (Finset.mem_filter.mp hmem).2 p (hp.mem_primeFactors hd (by have := (inI hmem).1; omega)))
    (fun _ h => (Finset.mem_filter.mp h).2)
  by_contra he
  have pointwise (m : ℕ) (hm : m ∈ S) :
      lam*g n m - g n m*charges y m ≤ (if ¬Squarefree m then 2 else 0) := by
    have gt : 1 < m := by have := (inI hm).1; nlinarith
    have maxM : (m:ℝ) ≤ X := (by exact_mod_cast (show m ≤ n^2+2*n by
        have h := (inI hm).2; nlinarith) : (m:ℝ) ≤ ((n^2+2*n:ℕ):ℝ)).trans htop
    by_cases hs : Squarefree m
    · rw [if_neg (not_not.mpr hs)]
      have hl : 3 ≤ m.primeFactorsList.length := by
        by_contra! neg
        apply he
        refine ⟨m,(inI hm).1,(inI hm).2,(p2_iff_length (by omega)).2 ⟨?_,by omega⟩⟩
        by_contra! hempty
        have eq : m.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
        have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
        simp [eq] at hprod; omega
      have hmLog := div_le_div_of_nonneg_right (Real.log_le_log (by positivity : (0:ℝ) < m) maxM)
        (Real.log_pos hy).le
      have hp := squarefree_charge hs y
      have ltcharge : lam ≤ charges y m := by
        dsimp [lam]; have ll : (3:ℝ) ≤ m.primeFactorsList.length := by exact_mod_cast hl
        linarith only [ll,hp,hmLog]
      linear_combination mul_le_mul_of_nonneg_left ltcharge (hwt m).1
    · rw [if_pos hs]
      have hch : 0 ≤ charges y m := Finset.sum_nonneg fun p _ => le_max_left .. 
      have hm1 := mul_le_mul_of_nonneg_right hlam (hwt m).1
      change _ ≤ _ at hm1
      dsimp [lam]
      linarith only [hm1,(hwt m).2,mul_nonneg (hwt m).1 hch]
  have total := Finset.sum_le_sum pointwise
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at total
  have badsum : (∑ _m ∈ bad, (2:ℝ)) = 2*(bad.card:ℝ) := by simp [mul_comm]
  change lam * (∑ m ∈ S, g n m) - ∑ m ∈ S, g n m*charges y m ≤ ∑ _m ∈ bad, (2:ℝ) at total
  rw [badsum] at total
  exact (not_lt_of_ge (total.trans (mul_le_mul_of_nonneg_left count (by norm_num)))) margin

end
end LegendreP2.Richert
