import OppermannP2.HalfJointCriterion
import OppermannP2.HalfGreavesDensity

/-! The reciprocal-square coefficient and integer endpoint debit for a joint row. -/

namespace OppermannP2.HalfJoint

open Finset
open LegendreP2.Greaves (score score_mono)
open LegendreP2.Joint (squareWeight)
open LegendreP2.PrimeSquareDensity (finite_prime_bound prime_tail smallPrimes)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2.Elementary (up)
open private geometric_one width_floor from OppermannP2.HalfGreavesDensity

noncomputable section

/-- Summing the dyadic increases of a repeated-prime debit gives the
coefficient `(128*b-(J-2*Y)+256)/(5*2^b)`. -/
theorem weighted_prime_bound {J Y : ℝ} {b : ℕ} (hb : 13 ≤ b) (compatible : J-2*Y ≤ 128*b)
    (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (lo : ∀ p ∈ S, 2^b ≤ p) :
    (∑ p ∈ S, squareWeight J Y (score p)/(p:ℝ)^2) ≤ (128*b-(J-2*Y)+256)/(5*(2:ℝ)^b) := by
  classical
  let V := J-2*Y
  let K := max (b+1) (S.sup Nat.log2+1)
  let inds := Ico (b+1) K
  let P (j : ℕ) := S.filter fun p => 2^j ≤ p
  let v (p : ℕ) := 1/(p:ℝ)^2
  let A : ℝ := 128*((b:ℝ)+1)-V
  have hA : 0 ≤ A := by dsimp [A,V]; linarith only [compatible]
  have upper_bin (p : ℕ) (hp : p ∈ S) :
      squareWeight J Y (score p) ≤ A+128*∑ j ∈ inds, if 2^j ≤ p then (1:ℝ) else 0 := by
    have nz := (pr p hp).ne_zero
    have low := (Nat.le_log2 nz).mpr (lo p hp)
    have top : p.log2+1 ≤ K := (Nat.succ_le_succ (le_sup (f := Nat.log2) hp)).trans (le_max_right ..)
    have filt : inds.filter (fun j => 2^j ≤ p) = Ico (b+1) (p.log2+1) := by
      ext j
      simp only [inds, mem_filter, mem_Ico, ← Nat.le_log2 nz]
      omega
    rw [← sum_filter, filt, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega)]
    have castLow : (b:ℝ) ≤ p.log2 := by exact_mod_cast low
    have scoreUpper : score p ≤ 128*((p.log2:ℝ)+1) := by
      have edge : p ≤ 2^(p.log2+1) := by
        by_contra! missing
        have tooLarge := (Nat.le_log2 nz).mpr missing.le
        omega
      have bound := score_mono (x := (p:ℝ)) (by exact_mod_cast (pr p hp).pos)
        (show (p:ℝ) ≤ (2:ℝ)^(p.log2+1) by exact_mod_cast edge)
      rw [HalfGreaves.score_pow_two] at bound
      push_cast at bound
      exact bound
    unfold squareWeight A V
    push_cast
    refine max_le ?_ ((min_le_right _ _).trans ?_)
    · linarith only [castLow, compatible]
    · linarith only [scoreUpper]
  have tail (F : Finset ℕ) (j : ℕ) (hj : b ≤ j) (prime : ∀ p ∈ F, p.Prime)
      (lower : ∀ p ∈ F, 2^j ≤ p) : (∑ p ∈ F, v p) ≤ 1/(5*(2:ℝ)^j) := by
    have enough : (8192:ℝ) ≤ (2:ℝ)^j := calc
      _ = (2:ℝ)^13 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hb.trans hj)
    exact (finite_prime_bound F enough prime (fun p hp => by exact_mod_cast lower p hp)).trans
      (prime_tail enough).2.le
  have base := tail S b le_rfl pr lo
  have terms (j : ℕ) (hj : j ∈ inds) : (∑ p ∈ P j, v p) ≤ 1/(5*(2:ℝ)^j) :=
    tail (P j) j (by have := (mem_Ico.mp hj).1; omega)
      (fun p hp => pr p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  have geom : (∑ j ∈ inds, 1/(5*(2:ℝ)^j)) ≤ 1/(5*(2:ℝ)^b) := by
    have h := mul_le_mul_of_nonneg_left (geometric_one (b := b) (K := K)) (by norm_num : (0:ℝ) ≤ 1/5)
    simpa only [inds, mul_sum, one_div, mul_inv_rev, mul_comm] using h
  have swap : (∑ j ∈ inds, ∑ p ∈ P j, v p) = ∑ p ∈ S, ∑ j ∈ inds, if 2^j ≤ p then v p else 0 := by
    simp only [P, sum_filter]
    rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ S, (A+128*∑ j ∈ inds, if 2^j ≤ p then (1:ℝ) else 0)/(p:ℝ)^2 := by
      exact sum_le_sum fun p hp => div_le_div_of_nonneg_right (upper_bin p hp) (by positivity)
    _ = A*(∑ p ∈ S, v p)+128*(∑ j ∈ inds, ∑ p ∈ P j, v p) := by
      rw [swap, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [div_eq_mul_inv, add_mul, mul_assoc, Finset.sum_mul]
      simp only [v, one_div]
      congr 2
      apply sum_congr rfl
      intro j _
      split <;> simp_all only [one_mul, zero_mul, v]
    _ ≤ A*(1/(5*(2:ℝ)^b))+128*(1/(5*(2:ℝ)^b)) :=
      add_le_add (mul_le_mul_of_nonneg_left base hA)
        (mul_le_mul_of_nonneg_left ((sum_le_sum terms).trans geom) (by norm_num))
    _ = _ := by unfold A V; ring

def squareWords (lo hi bits Y Q : ℕ) : ℕ :=
  up (2*Q*(128*bits-(2*hi-2*Y)+256)) (5*(2:ℕ)^bits*Y) +
    up (4*Q) (2^min 50 ((lo-1)/128-HalfGreaves.cubeExponent hi))

/-- The actual weighted prime-square loss is covered by the two rounded
integers used in the joint replay. -/
theorem squareWords_sound {n lo hi bits Y Q : ℕ} (hn : 511 ≤ n)
    (hlo : 513 ≤ lo) (hhi : hi ≤ lo+128) (hb : 13 ≤ bits)
    (hY : 0 < Y) (yh : Y ≤ hi) (compatible : 2*hi-2*Y ≤ 128*bits)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    n^2+2*n < (T+1)^3 ∧
      (Q:ℝ)/H*(2*H*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤
        squareWords lo hi bits Y Q := by
  intro T H
  have hT : n^2+2*n < (T+1)^3 := (HalfGreaves.cube_bounds row).trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self T) (by decide))
  have len := width_floor hn (by omega : 1 ≤ lo) row
  have lim := HalfGreaves.cubeExponent_le_floor_of_score hlo hhi
  let saving := min 50 ((lo-1)/128-HalfGreaves.cubeExponent hi)
  have powLower : T*2^saving ≤ H := by
    dsimp [T]
    rw [← pow_add]
    have hs := min_le_right 50 ((lo-1)/128-HalfGreaves.cubeExponent hi)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      HalfGreaves.cubeExponent hi+saving ≤ (lo-1)/128)).trans len
  have yPos : 0 < (Y:ℝ) := by exact_mod_cast hY
  have HP : 0 < (H:ℝ) := by exact_mod_cast (by positivity : 0 < (2:ℕ)^((lo-1)/128)).trans_le len
  have sqCompat : ((2*hi:ℕ):ℝ)-2*(Y:ℝ) ≤ 128*(bits:ℝ) := by
    have eq : ((2*hi-2*Y:ℕ):ℝ) = ((2*hi:ℕ):ℝ)-2*(Y:ℝ) := by
      rw [Nat.cast_sub (Nat.mul_le_mul_left 2 yh)]
      push_cast
      rfl
    rw [← eq]
    exact_mod_cast compatible
  have endpoint : (Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ up (4*Q) (2^saving) := by
    have shift : (T:ℝ)/(H:ℝ) ≤ 1/(2:ℝ)^saving := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [div_mul_eq_mul_div]
      have castLower : (T:ℝ)*(2:ℝ)^saving ≤ H := by exact_mod_cast powLower
      exact (div_le_iff₀ HP).mpr (by simpa only [one_mul] using castLower)
    have factor : (3*(Y:ℝ)-(2*hi:ℕ))/Y ≤ 1 := (div_le_one yPos).mpr (by
      have dep : (Y:ℝ) ≤ hi := by exact_mod_cast yh
      push_cast
      linarith only [dep])
    have rounding := up_real (4*Q) (2^saving) (by positivity)
    push_cast at rounding
    calc
      _ = ((3*(Y:ℝ)-(2*hi:ℕ))/Y)*(4*(Q:ℝ)*((T:ℝ)/H)) := by ring
      _ ≤ 1*(4*(Q:ℝ)*((T:ℝ)/H)) := mul_le_mul_of_nonneg_right factor (by positivity)
      _ ≤ 1*(4*(Q:ℝ)*(1/(2:ℝ)^saving)) := by gcongr
      _ ≤ _ := le_trans (by ring_nf; exact le_rfl) rounding
  have small := weighted_prime_bound hb sqCompat (smallPrimes ((2:ℝ)^bits) T)
    (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp => by exact_mod_cast (mem_filter.mp hp).2.2)
  have main : (2*(Q:ℝ)/Y)*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T ≤
      up (2*Q*(128*bits-(2*hi-2*Y)+256)) (5*(2:ℕ)^bits*Y) := by
    refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2*(Q:ℝ)/Y)).trans ?_
    have rounding := up_real (2*Q*(128*bits-(2*hi-2*Y)+256)) (5*(2:ℕ)^bits*Y) (by positivity)
    refine (le_of_eq ?_).trans rounding
    push_cast [Nat.cast_sub compatible, Nat.cast_sub (Nat.mul_le_mul_left 2 yh)]
    have zp : (2:ℝ)^bits ≠ 0 := by positivity
    field_simp [yPos.ne', zp]
  refine ⟨hT, ?_⟩
  have normalize : (Q:ℝ)/H*(2*H*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y =
      (2*(Q:ℝ)/Y)*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T+(Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y := by
    field_simp [HP.ne', yPos.ne']
  rw [normalize, squareWords, Nat.cast_add]
  exact add_le_add main endpoint

#print axioms weighted_prime_bound
#print axioms squareWords_sound

end

end OppermannP2.HalfJoint
