module

public import LegendreP2.PrimeSquareDensity.Abel
public import LegendreP2.PrimeSquareDensity.Wheel
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
namespace LegendreP2.PrimeSquareDensity
open Finset

theorem finite_prime_bound (S : Finset ℕ) {z : ℝ} (hz : 8192≤z)
    (pr : ∀ p∈S, p.Prime) (lo : ∀ p∈S, z≤(p:ℝ)) :
    ∑p∈S, 1/(p:ℝ)^2 ≤ (192/1001)/z+64/z^2 :=
  finite_bound S (by linarith) lo (fun _ ht => interval_count S hz ht pr lo)

/-- The reciprocal-square estimate for all primes at or above a real threshold. -/
theorem prime_tail {z : ℝ} (hz : 8192≤z) :
    (∑' p : {p : ℕ // p.Prime ∧ z≤(p:ℝ)}, 1/(p.val:ℝ)^2) ≤ (192/1001)/z+64/z^2 ∧
    (192/1001)/z+64/z^2 < 1/(5*z) := by
  refine ⟨(tsum_bound Nat.Prime (by linarith : 0<z) ?_).2,budget_lt hz⟩
  intro S hs t ht
  exact interval_count S hz ht (fun p h=>(hs p h).1) (fun p h=>(hs p h).2)

private theorem strong_tail (S : Finset ℕ) {j : ℕ} (hj : 15≤j)
    (pr : ∀ p∈S,p.Prime) (lo : ∀p∈S,2^j≤p) :
    ∑p∈S, 1/(p:ℝ)^2 ≤ (195/1000)/(2:ℝ)^j := by
  have z : (32768:ℝ) ≤ (2:ℝ)^j := by
    calc 32768 = (2:ℝ)^15 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hj
  refine (finite_prime_bound S (by linarith : 8192≤(2:ℝ)^j) pr
    (fun p hp=>by exact_mod_cast lo p hp)).trans ?_
  have pos : (0:ℝ) < 2^j := by positivity
  field_simp
  nlinarith only [z, pos]

/-- The score at the upper edge of the prime's dyadic bin bounds its square charge. -/
def binWeight (p : ℕ) : ℝ := 128*((p.log2:ℝ)+1)-1056

theorem weighted_prime_sum (S : Finset ℕ) (pr : ∀p∈S,p.Prime) (lo : ∀p∈S,2^15≤p) :
    ∑p∈S, binWeight p/(p:ℝ)^2 ≤ 1120*(195/1000)/(2:ℝ)^15 := by
  classical
  let K := max 15 (S.sup Nat.log2 + 1)
  let inds := Ico 15 K
  let P (j : ℕ) := S.filter fun p : ℕ => 2^j≤p
  let v (p : ℕ) := 1/(p:ℝ)^2
  have eqn (p : ℕ) (hp : p∈S) :
      binWeight p = 864+128*∑j∈inds, (if 2^j≤p then (1:ℝ) else 0) := by
    have nz := (pr p hp).ne_zero
    have high : p.log2+1 ≤ K := (Nat.succ_le_succ (le_sup (f:=Nat.log2) hp)).trans (le_max_right ..)
    have low := (Nat.le_log2 nz).mpr (lo p hp)
    have filt : inds.filter (fun j=>2^j≤p) = Ico 15 (p.log2+1) := by
      ext j
      simp only [inds,mem_filter,mem_Ico,← Nat.le_log2 nz]
      omega
    rw [← sum_filter,filt,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub (by omega)]
    unfold binWeight
    push_cast
    ring
  have expand : ∑p∈S,binWeight p/(p:ℝ)^2 =
      864 * (∑ p∈S,v p) + 128*∑ j∈inds, ∑ p∈P j, v p := by
    have interchange : (∑ j∈inds,∑ p∈P j, v p) =
        ∑p∈S, ∑j∈inds, if 2^j≤p then v p else 0 := by
      simp only [P,Finset.sum_filter]; rw [Finset.sum_comm]
    rw [interchange,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [eqn p hp]
    rw [div_eq_mul_inv,add_mul,mul_assoc,Finset.sum_mul]
    simp only [v,one_div]
    congr 2
    apply sum_congr rfl
    intro j _
    split <;> simp_all only [one_mul,zero_mul,v]
  have base := strong_tail S (le_refl 15) pr lo
  have terms (j : ℕ) (hj : j∈inds) : ∑p∈P j, v p ≤ (195/1000)/(2:ℝ)^j :=
    strong_tail _ (mem_Ico.mp hj).1 (fun p hp=>pr _ (mem_filter.mp hp).1) (fun _ hp=>(mem_filter.mp hp).2)
  have geom : (∑j∈inds, (195/1000)/(2:ℝ)^j) ≤ (195/1000)*2/(2:ℝ)^15 := by
    have pos : 0≤(1/2:ℝ)^K := by positivity
    simp only [inds, div_eq_mul_inv,←inv_pow,←mul_sum]
    rw [geom_sum_Ico (by norm_num : (2:ℝ)⁻¹≠1) (le_max_left 15 _)]
    norm_num
    dsimp [K] at pos
    linarith only [pos]
  rw [expand]
  change (∑p∈S,v p)≤_ at base
  linarith only [base,(sum_le_sum terms).trans geom]

end LegendreP2.PrimeSquareDensity
