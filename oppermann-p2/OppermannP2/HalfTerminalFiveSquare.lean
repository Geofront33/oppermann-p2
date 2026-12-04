import OppermannP2.HalfJointSquare

/-! The archived five-column repeat-prime debit for the actual half-tent width. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 HalfJoint
open LegendreP2.PrimeSquareDensity (smallPrimes)
open private width_floor from OppermannP2.HalfGreavesDensity

set_option maxRecDepth 9000

def squareWord (y : ℕ) : ℕ := Elementary.up (2*Grid.Q*1088) (5*8192*y)+1

theorem square_loss {n lo hi : ℕ} (large : 511 ≤ n)
    (lower : 25984 ≤ lo) (ordered : lo ≤ hi) (upper : hi ≤ 29504)
    (limits : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-416
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 8192 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareWord Y := by
  intro T H Y
  have cube : n^2+2*n < (T+1)^3 :=
    (HalfGreaves.cube_bounds limits).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have len := width_floor large (by omega : 1 ≤ lo) limits
  have hH : (0:ℝ)<H := by exact_mod_cast (Nat.two_pow_pos ((lo-1)/128)).trans_le len
  have yNat : 0<Y := by dsimp [Y]; omega
  have yPos : (0:ℝ)<Y := Nat.cast_pos.mpr yNat
  have width : T*2^45≤H := by
    have bound : HalfGreaves.cubeExponent hi ≤ 154 := by
      unfold HalfGreaves.cubeExponent Elementary.up
      omega
    unfold T
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show HalfGreaves.cubeExponent hi+45 ≤ (lo-1)/128
      by omega)).trans len
  have cubeFrac : (T:ℝ)/H ≤ 1/(2:ℝ)^45 := by
    apply (div_le_iff₀ hH).mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast width)
  have yCast : (Y:ℝ)=(hi:ℝ)-416 := Nat.cast_sub (by omega)
  have rebate : ((2*hi:ℕ):ℝ)-2*(Y:ℝ)=832 := by rw [yCast]; push_cast; ring
  have endpoint : (Grid.Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ 1 := by
    have coeff : (3*(Y:ℝ)-(2*hi:ℕ))/Y ≤ 1 := (div_le_one yPos).mpr (by linarith only [rebate])
    calc
      _ = ((3*(Y:ℝ)-(2*hi:ℕ))/Y)*(4*(Grid.Q:ℝ)*((T:ℝ)/H)) := by ring
      _ ≤ 1*(4*(Grid.Q:ℝ)*((T:ℝ)/H)) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ ≤ 1*(4*(Grid.Q:ℝ)*(1/(2:ℝ)^45)) := by gcongr
      _ ≤ _ := by norm_num [Grid.Q]
  have model : squareSum 8192 (2*hi:ℕ) Y T ≤ 1088/((5:ℝ)*8192) := by
    have h := weighted_prime_bound (J:=((2*hi:ℕ):ℝ)) (Y:=(Y:ℝ)) (b:=13) (by decide)
      (by rw [rebate]; norm_num) (smallPrimes 8192 T)
      (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp => by
        have bound : (8192:ℝ) ≤ (_:ℕ) := (mem_filter.mp hp).2.2
        exact_mod_cast bound)
    rw [rebate] at h
    exact h.trans_eq (by norm_num)
  have rounded := FiniteTriangle.up_real (2*Grid.Q*1088) (5*8192*Y) (by positivity)
  have main : 2*(Grid.Q:ℝ)/Y*squareSum 8192 (2*hi:ℕ) Y T ≤
      Elementary.up (2*Grid.Q*1088) (5*8192*Y) := by
    push_cast at rounded
    calc
      _ ≤ 2*(Grid.Q:ℝ)/Y*(1088/((5:ℝ)*8192)) := mul_le_mul_of_nonneg_left model (by positivity)
      _ = _ := by ring
      _ ≤ _ := rounded
  refine ⟨cube,?_⟩
  have split : (Grid.Q:ℝ)/H*(2*H*squareSum 8192 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y =
      2*(Grid.Q:ℝ)/Y*squareSum 8192 (2*hi:ℕ) Y T+(Grid.Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y := by
    field_simp [hH.ne',yPos.ne']
  rw [split, squareWord, Nat.cast_add, Nat.cast_one]
  exact add_le_add main endpoint

#print axioms square_loss

end OppermannP2.HalfTerminalFive
