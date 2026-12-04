module

public import LegendreP2.GreavesAnalyticGroup

@[expose] public section

namespace LegendreP2.Greaves.Bank
open Finset Elementary FiniteTriangle
noncomputable section

/-- Upper elementary coefficient with the mass of j already selected primes
removed. This matters for small, completely counted score buckets. -/
def hiCoeff (Q ceiling high : ℕ) : ℕ→ℕ
  | 0 => Q
  | j+1 => up (hiCoeff Q ceiling high j * (high-Q*j/ceiling)) (Q*(j+1))

private theorem upper_next (B : Finset ℕ) {U : ℕ} (u : 0<U)
    (p0 : ∀p∈B,0<p) (top : ∀p∈B,p≤U) (j : ℕ) :
    (j+1:ℝ)*BlockSieve.coeff B (j+1) ≤
      ((∑p∈B,(p:ℝ)⁻¹)-j/U)*BlockSieve.coeff B j := by
  rw [coeff_eq,coeff_eq,←Nat.cast_add_one,adjacent_identity]
  unfold e
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  obtain ⟨sub,count⟩ := mem_powersetCard.mp ht
  rw [mul_comm (∏p∈T,(p:ℝ)⁻¹),sum_sdiff_eq_sub sub]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p _=>inv_nonneg.mpr (Nat.cast_nonneg _))
  apply sub_le_sub_left
  have le := sum_le_sum (s:=T) (fun p hp=>inv_anti₀ (by exact_mod_cast p0 p (sub hp) : (0:ℝ)<p)
    (by exact_mod_cast top p (sub hp) : (p:ℝ)≤U))
  simpa [count,nsmul_eq_mul,div_eq_mul_inv] using le

theorem hiCoeff_sound {Q U high : ℕ} (B : Finset ℕ) (hq : 0<Q) (u : 0<U)
    (p0 : ∀p∈B,0<p) (top : ∀p∈B,p≤U)
    (bound : (Q:ℝ)*(∑p∈B,(p:ℝ)⁻¹)≤high) (j : ℕ) :
    (Q:ℝ)*BlockSieve.coeff B j≤hiCoeff Q U high j := by
  induction j with
  | zero => simp [hiCoeff,BlockSieve.coeff,BlockSieve.divisor]
  | succ j ih =>
    have adj := upper_next B u p0 top j
    let S := ∑p∈B,(p:ℝ)⁻¹
    let F := high-Q*j/U
    have floor : ((Q*j/U:ℕ):ℝ)≤(Q:ℝ)*j/U := by
      apply (le_div_iff₀ (by exact_mod_cast u)).mpr
      exact_mod_cast Nat.div_mul_le_self (Q*j) U
    have rate : (Q:ℝ)*(S-j/U)≤F := by
      have sub : (high:ℝ)-(Q*j/U:ℕ)≤F := by
        by_cases l : Q*j/U≤high
        · rw [show (F:ℝ)=(high:ℝ)-(Q*j/U:ℕ) by dsimp [F];rw [Nat.cast_sub l]]
        · dsimp [F];rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
          exact sub_nonpos.mpr (by exact_mod_cast (by omega : high≤Q*j/U))
      change (Q:ℝ)*S≤high at bound
      apply le_trans _ sub
      ring_nf at floor ⊢
      linarith only [floor,bound]
    have coef : 0≤BlockSieve.coeff B j := sum_nonneg fun _ _=>by positivity
    have qr : 0<(Q:ℝ) := by exact_mod_cast hq
    have jp : 0<(j:ℝ)+1 := by positivity
    have fact := mul_le_mul_of_nonneg_right rate coef
    have next := mul_le_mul_of_nonneg_left adj qr.le
    have term := mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg (α:=ℝ) F)
    have out := up_real (hiCoeff Q U high j*F) (Q*(j+1)) (by positivity)
    push_cast at out
    apply le_trans _ out
    apply (le_div_iff₀ (mul_pos qr jp)).mpr
    change (↑j+1)*BlockSieve.coeff B (j+1) ≤ (S-j/U)*BlockSieve.coeff B j at adj
    have order : (Q:ℝ)*((j+1)*BlockSieve.coeff B (j+1))≤ F*BlockSieve.coeff B j := by
      change (Q:ℝ)*((j+1)*BlockSieve.coeff B (j+1)) ≤ Q*((S-j/U)*BlockSieve.coeff B j) at next
      linarith only [next,fact]
    linarith only [mul_le_mul_of_nonneg_left order qr.le,term]

end
end LegendreP2.Greaves.Bank
