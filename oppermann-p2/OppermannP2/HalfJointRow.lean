import OppermannP2.HalfJointReplay
import OppermannP2.HalfJointSquare

/-! The integer row margin on the two physical half windows. -/

namespace OppermannP2.HalfJoint

open Finset LegendreP2
open LegendreP2.Joint (marked)
open SievePointwise (halfSupport mem_halfSupport)
open HalfGreaves (peakWeight)
open Greaves (score)
open Cutpoints (edge Dusart56)
open FiniteSieve (smallScore)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2.PrimeSquareDensity (smallPrimes)
open private width_floor from OppermannP2.HalfGreavesDensity

noncomputable section

def grossWord (base hi Y : ℕ) : ℕ := base*(3*Y-2*hi)/Y

/-- Odd multiples halve the reciprocal-square term. The endpoint word
keeps the joint residual factor. -/
def squareWordsOdd (lo hi bits Y Q : ℕ) : ℕ :=
  up (Q*(128*bits-(2*hi-2*Y)+256)) (5*(2:ℕ)^bits*Y) +
    up (2*Q*(3*Y-2*hi)) (2^min 50 ((lo-1)/128-HalfGreaves.cubeExponent hi)*Y)

theorem squareWordsOdd_sound {n lo hi bits Y Q : ℕ} (hn : 511 ≤ n)
    (hlo : 513 ≤ lo) (hhi : hi ≤ lo+128) (hb : 13 ≤ bits)
    (hY : 0 < Y) (yh : Y ≤ hi) (lam : 2*hi ≤ 3*Y)
    (compatible : 2*hi-2*Y ≤ 128*bits) (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    n^2+2*n < (T+1)^3 ∧ Even T ∧
      (Q:ℝ)/H*(H*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T+2*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤
        squareWordsOdd lo hi bits Y Q := by
  intro T H
  have cube : n^2+2*n < (T+1)^3 := (HalfGreaves.cube_bounds row).trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self T) (by decide))
  have ceil : 2*hi ≤ 384*HalfGreaves.cubeExponent hi :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < (384:ℕ))).mp (le_refl _)
  have exponent : 0 < HalfGreaves.cubeExponent hi := by omega
  have parity : Even T := by
    refine ⟨(2:ℕ)^(HalfGreaves.cubeExponent hi-1), ?_⟩
    calc
      T = (2:ℕ)^((HalfGreaves.cubeExponent hi-1)+1) := congrArg (fun e => (2:ℕ)^e) (by omega)
      _ = _ := by rw [pow_succ, Nat.mul_two]
  have len := width_floor hn (by omega : 1 ≤ lo) row
  have lim := HalfGreaves.cubeExponent_le_floor_of_score hlo hhi
  let saving := min 50 ((lo-1)/128-HalfGreaves.cubeExponent hi)
  have powLower : T*2^saving ≤ H := by
    dsimp [T]
    rw [←pow_add]
    have hs := min_le_right 50 ((lo-1)/128-HalfGreaves.cubeExponent hi)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      HalfGreaves.cubeExponent hi+saving ≤ (lo-1)/128)).trans len
  have yPos : 0 < (Y:ℝ) := by exact_mod_cast hY
  have HPos : 0 < (H:ℝ) := by exact_mod_cast (by positivity : 0 < (2:ℕ)^((lo-1)/128)).trans_le len
  have sqCompat : ((2*hi:ℕ):ℝ)-2*(Y:ℝ) ≤ 128*(bits:ℝ) := by
    have casted : ((2*hi-2*Y:ℕ):ℝ) ≤ 128*(bits:ℝ) := by exact_mod_cast compatible
    rw [Nat.cast_sub (Nat.mul_le_mul_left 2 yh)] at casted
    push_cast at casted ⊢
    exact casted
  have lamNN : 0 ≤ 3*(Y:ℝ)-((2*hi:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast lam)
  have main : (Q:ℝ)/Y*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T ≤
      up (Q*(128*bits-(2*hi-2*Y)+256)) (5*(2:ℕ)^bits*Y) := by
    have small := weighted_prime_bound hb sqCompat (smallPrimes ((2:ℝ)^bits) T)
      (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp => by exact_mod_cast (mem_filter.mp hp).2.2)
    refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (Q:ℝ)/Y)).trans ?_
    have round := up_real (Q*(128*bits-(2*hi-2*Y)+256)) (5*(2:ℕ)^bits*Y) (by positivity)
    refine (le_of_eq ?_).trans round
    push_cast [Nat.cast_sub compatible, Nat.cast_sub (Nat.mul_le_mul_left 2 yh)]
    have bitPower : (2:ℝ)^bits ≠ 0 := by positivity
    field_simp [yPos.ne',bitPower]
  have endpoint : (Q:ℝ)/H*(2*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤
      up (2*Q*(3*Y-2*hi)) (2^saving*Y) := by
    have shift : (T:ℝ)/(H:ℝ) ≤ 1/(2:ℝ)^saving := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [div_mul_eq_mul_div]
      have castLower : (T:ℝ)*(2:ℝ)^saving ≤ H := by exact_mod_cast powLower
      exact (div_le_iff₀ HPos).mpr (by simpa only [one_mul] using castLower)
    have round := up_real (2*Q*(3*Y-2*hi)) (2^saving*Y) (by positivity)
    calc
      _ = (2*(Q:ℝ)*(3*(Y:ℝ)-(2*hi:ℕ))/Y)*((T:ℝ)/H) := by ring
      _ ≤ (2*(Q:ℝ)*(3*(Y:ℝ)-(2*hi:ℕ))/Y)*(1/(2:ℝ)^saving) :=
        mul_le_mul_of_nonneg_left shift (by positivity)
      _ = ((2*Q*(3*Y-2*hi):ℕ):ℝ)/((2^saving*Y:ℕ):ℝ) := by
        push_cast [Nat.cast_sub lam]
        have power : (2:ℝ)^saving ≠ 0 := by positivity
        field_simp [yPos.ne',power]
      _ ≤ _ := round
  refine ⟨cube, parity, ?_⟩
  have normalize : (Q:ℝ)/H*(H*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T+
      2*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y =
      (Q:ℝ)/Y*squareSum ((2:ℝ)^bits) (2*hi:ℕ) Y T+
        (Q:ℝ)/H*(2*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y := by
    field_simp [HPos.ne',yPos.ne']
  rw [normalize,squareWordsOdd,Nat.cast_add]
  exact add_le_add main endpoint

private theorem holdsAt_of_row_words_with_loss {n lo hi bits Y Q base marks squareWord T : ℕ}
    {loss : ℝ}
    (large : 511 ≤ n) (yPos : 0 < Y) (yLe : Y ≤ hi)
    (lam : 2*hi ≤ 3*Y) (compatible : 2*hi-2*Y ≤ 128*bits)
    (row : InFiniteScore lo hi n)
    (bound : ∀ a, (∀ m ∈ halfSupport n a ((2:ℝ)^bits), n^2 < m ∧ m < (n+1)^2) →
      squareAllowance n a T ((2:ℝ)^bits) (2*hi:ℕ) Y ≤ loss)
    (square : (Q:ℝ)/width n*loss/Y ≤ squareWord)
    (roughWord : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (base:ℝ) ≤ (Q:ℝ)/width n*∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m)
    (markedWord : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Q:ℝ)/width n*(∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m*marked (2*hi:ℕ) Y m)/Y
        ≤ marks)
    (margin : marks+squareWord < grossWord base hi Y) : HoldsAt n := by
  let J : ℝ := ((2*hi:ℕ):ℝ)
  let normal := (Q:ℝ)/width n/Y
  have y : 0 < (Y:ℝ) := by exact_mod_cast yPos
  have Jcast : J = 2*(hi:ℝ) := by unfold J; push_cast; rfl
  have positive : 0 ≤ 3*(Y:ℝ)-J := by
    rw [Jcast]
    have casted : (2:ℝ)*hi ≤ 3*(Y:ℝ) := by exact_mod_cast lam
    linarith only [casted]
  have primeStart : J-2*Y ≤ score ((2:ℝ)^bits) := by
    have h : ((2*hi-2*Y:ℕ):ℝ) ≤ 128*(bits:ℝ) := by exact_mod_cast compatible
    rw [Nat.cast_sub (Nat.mul_le_mul_left 2 yLe)] at h
    unfold score
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    push_cast at h
    linarith only [h,Jcast]
  have window : n^2+2*n ≤ (n+1)^2 := by
    have identity : (n+1)^2 = n^2+2*n+1 := by ring
    omega
  have scoreCap : score (n^2+2*n:ℕ) ≤ J := by
    apply (HalfGreaves.score_le_iff_pow_le (by omega : 0<n^2+2*n)).mpr
    calc
      (n^2+2*n)^128 ≤ ((n+1)^2)^128 := Nat.pow_le_pow_left window _
      _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
      _ ≤ ((2:ℕ)^hi)^2 := Nat.pow_le_pow_left row.2 _
      _ = _ := by rw [←pow_mul,Nat.mul_comm hi]
  have realNet : (marks:ℝ)+squareWord < grossWord base hi Y := by
    exact_mod_cast margin
  refine holdsAt_of_debits_with_loss (T:=T) (normalization:=normal) (B:=grossWord base hi Y)
    (D:=marks) (C:=squareWord) (by omega) (by positivity)
    y.le positive primeStart scoreCap (by unfold normal width; positivity) bound ?_ ?_ ?_ realNet
  · intro a ha
    have rounding : (grossWord base hi Y:ℝ)*Y ≤ (base:ℝ)*(3*Y-J) := by
      have h := Nat.div_mul_le_self (base*(3*Y-2*hi)) Y
      have result : ((grossWord base hi Y:ℕ):ℝ)*Y ≤ ((base*(3*Y-2*hi):ℕ):ℝ) := by
        exact_mod_cast h
      rw [Nat.cast_mul,Nat.cast_sub lam] at result
      simpa [J] using result
    apply ((le_div_iff₀ y).mpr rounding).trans
    have baseSound := mul_le_mul_of_nonneg_right (roughWord a ha)
      (div_nonneg positive y.le)
    refine (le_of_eq ?_).trans (baseSound.trans_eq ?_)
    · ring
    · unfold normal
      ring
  · intro a ha
    exact (le_of_eq (by unfold normal J; ring)).trans (markedWord a ha)
  · exact (le_of_eq (by unfold normal width; ring)).trans square

/-- Directed rounding of the three independent words implies positive
joint sieve mass on each of the two half tents. -/
theorem holdsAt_of_row_words {n lo hi bits Y Q base marks : ℕ}
    (large : 511 ≤ n) (loBig : 513 ≤ lo) (widthBound : hi ≤ lo+128)
    (bitsMin : 13 ≤ bits) (yPos : 0 < Y) (yLe : Y ≤ hi)
    (lam : 2*hi ≤ 3*Y) (compatible : 2*hi-2*Y ≤ 128*bits)
    (row : InFiniteScore lo hi n)
    (roughWord : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (base:ℝ) ≤ (Q:ℝ)/width n*∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m)
    (markedWord : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Q:ℝ)/width n*(∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m*marked (2*hi:ℕ) Y m)/Y
        ≤ marks)
    (margin : marks+squareWords lo hi bits Y Q < grossWord base hi Y) : HoldsAt n := by
  obtain ⟨cube,square⟩ := squareWords_sound (Q:=Q) large loBig widthBound bitsMin yPos yLe compatible row
  have lamNN : 0 ≤ 3*(Y:ℝ)-((2*hi:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast lam)
  exact holdsAt_of_row_words_with_loss large yPos yLe lam compatible row
    (fun _ inside => squareAllowance_le cube lamNN inside) square roughWord markedWord margin

/-- The same integer row criterion with the odd physical square allowance. -/
theorem holdsAt_of_row_words_odd {n lo hi bits Y Q base marks : ℕ}
    (large : 511 ≤ n) (loBig : 513 ≤ lo) (widthBound : hi ≤ lo+128)
    (bitsMin : 13 ≤ bits) (yPos : 0 < Y) (yLe : Y ≤ hi)
    (lam : 2*hi ≤ 3*Y) (compatible : 2*hi-2*Y ≤ 128*bits)
    (row : InFiniteScore lo hi n)
    (roughWord : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (base:ℝ) ≤ (Q:ℝ)/width n*∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m)
    (markedWord : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Q:ℝ)/width n*(∑ m ∈ halfSupport n a ((2:ℝ)^bits), peakWeight n a m*marked (2*hi:ℕ) Y m)/Y
        ≤ marks)
    (margin : marks+squareWordsOdd lo hi bits Y Q < grossWord base hi Y) : HoldsAt n := by
  obtain ⟨cube, even, square⟩ :=
    squareWordsOdd_sound (Q:=Q) large loBig widthBound bitsMin yPos yLe lam compatible row
  have lamNN : 0 ≤ 3*(Y:ℝ)-((2*hi:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast lam)
  have zGT : (2:ℝ) < (2:ℝ)^bits :=
    (show (2:ℝ) < (2:ℝ)^13 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) bitsMin)
  exact holdsAt_of_row_words_with_loss large yPos yLe lam compatible row
    (fun _ inside => squareAllowance_odd_le zGT cube even lamNN inside) square roughWord markedWord margin

#print axioms squareWordsOdd_sound
#print axioms holdsAt_of_row_words
#print axioms holdsAt_of_row_words_odd

end
end OppermannP2.HalfJoint
