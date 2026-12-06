import OppermannP2.HalfJointSquare

/-! The archived five-column repeat-prime debit for the actual half-tent width. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 HalfJoint
open LegendreP2.PrimeSquareDensity (smallPrimes)
open private width_floor from OppermannP2.HalfGreavesDensity

set_option maxRecDepth 9000

def squareWordAt (bits y : ℕ) : ℕ :=
  Elementary.up (2*Grid.Q*1088) (5*8192*y) + Elementary.up (4*Grid.Q) (2^bits)

def squareWord (y : ℕ) : ℕ := Elementary.up (2*Grid.Q*1088) (5*8192*y)+1

theorem square_loss_at_width {n lo hi bits : ℕ} (large : 511 ≤ n)
    (lower : 1 ≤ lo) (live : 416 < hi) (separation : HalfGreaves.cubeExponent hi+bits ≤ (lo-1)/128)
    (limits : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-416
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 8192 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareWordAt bits Y := by
  intro T H Y
  have cube : n^2+2*n < (T+1)^3 :=
    (HalfGreaves.cube_bounds limits).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have len := width_floor large lower limits
  have hH : (0:ℝ)<H := by exact_mod_cast (Nat.two_pow_pos ((lo-1)/128)).trans_le len
  have yNat : 0<Y := Nat.sub_pos_of_lt live
  have yPos : (0:ℝ)<Y := Nat.cast_pos.mpr yNat
  have width : T*2^bits≤H := by
    unfold T
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) separation).trans len
  have cubeFrac : (T:ℝ)/H ≤ 1/(2:ℝ)^bits := by
    apply (div_le_iff₀ hH).mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast width)
  have yCast : (Y:ℝ)=(hi:ℝ)-416 := Nat.cast_sub (by omega)
  have rebate : ((2*hi:ℕ):ℝ)-2*(Y:ℝ)=832 := by rw [yCast]; push_cast; ring
  have endpoint : (Grid.Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤
      Elementary.up (4*Grid.Q) (2^bits) := by
    have coeff : (3*(Y:ℝ)-(2*hi:ℕ))/Y ≤ 1 := (div_le_one yPos).mpr (by linarith only [rebate])
    calc
      _ = ((3*(Y:ℝ)-(2*hi:ℕ))/Y)*(4*(Grid.Q:ℝ)*((T:ℝ)/H)) := by ring
      _ ≤ 1*(4*(Grid.Q:ℝ)*((T:ℝ)/H)) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ ≤ 1*(4*(Grid.Q:ℝ)*(1/(2:ℝ)^bits)) := by gcongr
      _ ≤ _ := by
        have bound := FiniteTriangle.up_real (4*Grid.Q) (2^bits) (Nat.two_pow_pos bits)
        push_cast at bound
        simpa [div_eq_mul_inv, mul_assoc] using bound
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
  rw [split, squareWordAt, Nat.cast_add]
  exact add_le_add main endpoint

theorem square_loss {n lo hi : ℕ} (large : 511 ≤ n)
    (lower : 25984 ≤ lo) (ordered : lo ≤ hi) (upper : hi ≤ 29504)
    (limits : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-416
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 8192 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ squareWord Y := by
  have cube : HalfGreaves.cubeExponent hi ≤ 154 := by
    unfold HalfGreaves.cubeExponent Elementary.up
    omega
  have bound := square_loss_at_width (bits:=45) large (by omega) (by omega)
    (by omega : HalfGreaves.cubeExponent hi+45 ≤ (lo-1)/128) limits
  simpa only [squareWordAt,squareWord,show Elementary.up (4*Grid.Q) (2^45)=1 by decide] using bound

#print axioms square_loss
#print axioms square_loss_at_width

end OppermannP2.HalfTerminalFive
