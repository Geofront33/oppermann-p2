module

public import LegendreP2.PrimeSquareDensity.Primes
public import LegendreP2.SquareLoss

@[expose] public section

namespace LegendreP2.PrimeSquareDensity
open Finset
noncomputable section
open scoped Classical

def smallPrimes (z : ℝ) (T : ℕ) := (Icc 1 T).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ))

def largeSquares (S : Finset ℕ) (T : ℕ) := S.filter (fun m => ∃ p : ℕ, T < p ∧ p^2 ∣ m)

/-- Each cofactor of a square larger than the cube-root threshold occurs
for at most one member of the open interval between consecutive squares. -/
theorem large_card {n T : ℕ} (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2) : (largeSquares S T).card ≤ T := by
  let L (d : ℕ) := S.filter (fun m => ∃ p : ℕ, m = d*p^2)
  have covered : largeSquares S T ⊆ (Icc 1 T).biUnion L := by
    intro m hm
    obtain ⟨hS,p,hp,d,hm⟩ := mem_filter.mp hm
    obtain ⟨low,high⟩ := inside m hS
    have dpos : 0 < d := by
      by_contra! hd
      have d0 : d=0 := by omega
      simp [d0] at hm
      omega
    have dmax : d ≤ T := by
      by_contra! hd
      have cub : (T+1)^3 ≤ p^2*d := by
        simpa [pow_succ] using Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) hd
      have mmax : m ≤ n^2+2*n := by nlinarith
      omega
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dpos,dmax⟩,mem_filter.mpr ⟨hS,p,hm.trans (mul_comm _ _)⟩⟩
  calc
    _ ≤ ((Icc 1 T).biUnion L).card := card_le_card covered
    _ ≤ ∑ d ∈ Icc 1 T, (L d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ Icc 1 T, 1 := by
      apply sum_le_sum
      intro d hd
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,p,hp⟩ := mem_filter.mp ha
      obtain ⟨hb,q,hq⟩ := mem_filter.mp hb
      have eq := SquareLoss.same_cofactor (mem_Icc.mp hd).1 (hp ▸ inside a ha) (hq ▸ inside b hb)
      simp [hp,hq,eq]
    _ = T := by simp

def allowance (S : Finset ℕ) (z : ℝ) (T : ℕ) (w : ℕ → ℝ) (M : ℝ) (m : ℕ) : ℝ :=
  (if m ∈ largeSquares S T then M else 0) +
  ∑ p ∈ smallPrimes z T, if p^2 ∣ m then w p else 0

theorem allowance_nonneg (S : Finset ℕ) (z : ℝ) (T : ℕ) (w : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p ∈ smallPrimes z T, 0 ≤ w p) (m : ℕ) :
    0 ≤ allowance S z T w M m := by
  unfold allowance
  exact add_nonneg (ite_nonneg hM le_rfl) (sum_nonneg fun p hp => ite_nonneg (hw p hp) le_rfl)

/-- The two endpoint losses use the maximum weight once for each small
prime and once for each large-square cofactor. -/
theorem allowance_sum {n T : ℕ} (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2) (z : ℝ) (w : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p ∈ smallPrimes z T, 0 ≤ w p ∧ w p ≤ M) :
    ∑ m ∈ S, allowance S z T w M m ≤
      2*(n:ℝ)*(∑ p ∈ smallPrimes z T, w p/(p:ℝ)^2) + 2*M*T := by
  let P := smallPrimes z T
  let L := largeSquares S T
  have fil : S.filter (· ∈ L) = L := by ext m; simp [L,largeSquares]
  have large : (∑ m ∈ S, if m ∈ L then M else 0) ≤ M*T := by
    rw [←sum_filter,fil,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast large_card cube S inside) hM
  have weights : ∑ p ∈ P, w p ≤ M*T := by
    have lim : P.card ≤ T := (card_le_card (filter_subset _ _)).trans_eq (by simp)
    calc
      _ ≤ ∑ _ ∈ P, M := sum_le_sum fun p hp => (hw p hp).2
      _ = M * P.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast lim) hM
  have small : (∑ m ∈ S, ∑ p ∈ P, if p^2 ∣ m then w p else 0) ≤
      2*(n:ℝ)*(∑ p ∈ P, w p/(p:ℝ)^2) + M*T := by
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ P, w p*(2*(n:ℝ)/(p:ℝ)^2+1) := by
        apply sum_le_sum
        intro p hp
        have pp := (mem_filter.mp hp).2.1
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hw p hp).1
        simpa only [Nat.cast_pow] using SquareLoss.multiples_bound (pow_pos pp.pos 2) S
          (fun m hm => ⟨(inside m hm).1,by nlinarith [(inside m hm).2]⟩)
      _ = 2*(n:ℝ)*(∑ p ∈ P, w p/(p:ℝ)^2) + ∑ p ∈ P, w p := by
        rw [mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring
      _ ≤ _ := add_le_add (le_refl _) weights
  unfold allowance
  rw [sum_add_distrib]
  change (∑ m ∈ S, if m ∈ L then M else 0) +
    (∑ m ∈ S, ∑ p ∈ P, if p^2 ∣ m then w p else 0) ≤ _
  dsimp only [P] at small
  linarith only [large,small]

theorem prime_squares_card_aux {n T : ℕ} {z : ℝ} (hz : 8192 ≤ z)
    (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2)
    (bad : ∀ m ∈ S, ∃ p : ℕ, p.Prime ∧ z ≤ (p:ℝ) ∧ p^2 ∣ m) :
    (S.card : ℝ) ≤ 2*n/(5*z) + 2*T := by
  let P := smallPrimes z T
  have point (m : ℕ) (hm : m ∈ S) : 1 ≤ allowance S z T (fun _ => 1) 1 m := by
    obtain ⟨p,pr,hp,dv⟩ := bad m hm
    by_cases big : T < p
    · have hL : m ∈ largeSquares S T := mem_filter.mpr ⟨hm,p,big,dv⟩
      simp only [allowance,ite_eq_left hL,le_add_iff_nonneg_right]
      exact sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
    · have inP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,by omega⟩,pr,hp⟩
      have one := single_le_sum (s:=P) (f:=fun q => if q^2 ∣ m then (1:ℝ) else 0)
        (fun q _ => ite_nonneg zero_le_one le_rfl) inP
      rw [ite_eq_left dv] at one
      exact one.trans (le_add_of_nonneg_left (ite_nonneg zero_le_one le_rfl))
  have total := sum_le_sum point
  have upper := allowance_sum cube S inside z (fun _ => 1) (M:=1) (by norm_num) (by simp)
  have pr (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2.1
  have bot (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2.2
  have reciprocal := (finite_prime_bound P hz pr bot).trans (budget_lt hz).le
  have h := mul_le_mul_of_nonneg_left reciprocal (show 0≤2*(n:ℝ) by positivity)
  simp only [sum_const, nsmul_eq_mul, mul_one] at total
  dsimp only [P] at h
  rw [←mul_div_assoc, mul_one] at h
  linarith only [total,upper,h]

theorem prime_squares_card {n : ℕ} {z : ℝ} (hz : 8192 ≤ z) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2)
    (bad : ∀ m ∈ S, ∃ p : ℕ, p.Prime ∧ z ≤ (p:ℝ) ∧ p^2 ∣ m) :
    (S.card : ℝ) ≤ 2*n/(5*z) + 2*(⌊((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)⌋₊ : ℕ) := by
  let X := n^2+2*n
  let r := (X:ℝ)^((3:ℝ)⁻¹)
  have rpos : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : r^3 = (X:ℝ) := Real.rpow_inv_natCast_pow (n:=3) (Nat.cast_nonneg _) (by decide)
  have hh := pow_lt_pow_left₀ (Nat.lt_floor_add_one r) rpos (by decide : (3:ℕ) ≠ 0)
  rw [hr] at hh
  have bound : X < (⌊r⌋₊+1)^3 := by exact_mod_cast hh
  simpa only [one_div] using prime_squares_card_aux hz bound S inside bad

/-- The count of all integers in the square window divisible by the square
of a prime at or above the real cutoff. -/
theorem interval_prime_squares (n : ℕ) {z : ℝ} (hz : 8192 ≤ z) :
    (((Ioo (n^2) ((n+1)^2)).filter (fun m : ℕ =>
      ∃ p : ℕ, p.Prime ∧ z ≤ (p:ℝ) ∧ p^2 ∣ m)).card : ℝ) ≤
      2*n/(5*z) + 2*(⌊((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)⌋₊ : ℕ) :=
  prime_squares_card hz _ (fun _ hm => mem_Ioo.mp (mem_filter.mp hm).1)
    (fun _ hm => (mem_filter.mp hm).2)

end
end LegendreP2.PrimeSquareDensity
