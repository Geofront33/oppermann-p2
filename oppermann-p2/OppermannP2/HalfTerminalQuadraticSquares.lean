import OppermannP2.HalfJointSquare
import OppermannP2.HalfTerminalQuadraticHard

/-! A covered integer allowance for repeated factors in the last terminal rows
needed before the D9 certificate begins. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 HalfJoint
open LegendreP2.Greaves (score)
open LegendreP2.Joint (squareWeight)
open LegendreP2.PrimeSquareDensity (smallPrimes)
open LegendreP2.Cutpoints (edge)
open private width_floor from OppermannP2.HalfGreavesDensity

private theorem squareSum_bound_trim {hi T trim : ℕ} (high : trim ≤ hi) (trimCap : trim ≤ 832) :
    let Y : ℕ := hi-trim
    squareSum 5793 (2*hi:ℕ) Y T ≤
      (268:ℝ)*(1664-2*(trim:ℝ))/5793^2 + (1920-2*(trim:ℝ))/(5*8192) := by
  classical
  intro Y
  let P := smallPrimes 5793 T
  let S := P.filter (fun p => p<8192)
  let R := P.filter (fun p => 8192≤p)
  let w (p : ℕ) := squareWeight ((2*hi:ℕ):ℝ) (Y:ℝ) (score p)/(p:ℝ)^2
  have hy : (Y:ℝ)=(hi:ℝ)-trim := Nat.cast_sub (by omega)
  have delta : ((2*hi:ℕ):ℝ)-2*(Y:ℝ)=2*(trim:ℝ) := by
    rw [hy]; push_cast; ring
  have trimReal : (trim:ℝ) ≤ 832 := by exact_mod_cast trimCap
  have coefficient : 0 ≤ 1664-2*(trim:ℝ) := by linarith
  have prime (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2.1
  have lower (p : ℕ) (hp : p∈P) : 5793≤p := by
    exact_mod_cast (mem_filter.mp hp).2.2
  have counted : S.card≤268 := by
    have top : edge (1664:ℕ) = (8192:ℝ) := by
      norm_num [edge,show ((1664:ℕ):ℝ)/128=(13:ℕ) by norm_num,Real.rpow_natCast]
    have subset : S ⊆ MarkBuckets.bucket 1600 1664 := by
      intro p hp
      obtain ⟨old,lt⟩ := mem_filter.mp hp
      have start : edge (1600:ℕ) ≤ (p:ℝ) := by
        by_contra! before
        have member : p ∈ Greaves.First.prior 1600 :=
          Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr before,prime p old⟩
        rw [HardReplay.cutoff_eq] at member
        exact (Nat.mem_primesBelow.mp member).1.not_ge (lower p old)
      have ends : (p:ℝ)<edge (1664:ℕ) := by rw [top]; exact_mod_cast lt
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ends.le)),prime p old,start,ends⟩
    have numeric : (Greaves.Bank.numbers 1600 1664).1=268 := by decide +kernel
    rw [Greaves.Bank.numbers_eq (by decide)] at numeric
    exact (card_le_card subset).trans_eq numeric
  have small (p : ℕ) (hp : p∈S) : w p≤(1664-2*(trim:ℝ))/(5793:ℝ)^2 := by
    obtain ⟨old,lt⟩ := mem_filter.mp hp
    have up : score p≤1664 := by
      have h := Greaves.score_mono (x:=(p:ℝ)) (by exact_mod_cast (prime p old).pos)
        (by exact_mod_cast lt.le : (p:ℝ) ≤ (2:ℝ)^13)
      rw [HalfGreaves.score_pow_two] at h
      norm_num at h
      exact h
    calc
      _ ≤ (1664-2*(trim:ℝ))/(p:ℝ)^2 := by
        unfold w
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold squareWeight
        rw [show 2*(Y:ℝ)-((2*hi:ℕ):ℝ)+score p = score p-(((2*hi:ℕ):ℝ)-2*(Y:ℝ)) by ring,delta]
        exact max_le coefficient ((min_le_right _ _).trans (by linarith only [up]))
      _ ≤ _ := div_le_div_of_nonneg_left coefficient (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast lower p old) 2)
  have near : (∑ p∈S,w p) ≤ (268:ℝ)*(1664-2*(trim:ℝ))/5793^2 := by
    calc
      _ ≤ ∑ _∈S,(1664-2*(trim:ℝ))/(5793:ℝ)^2 := sum_le_sum small
      _ = (S.card:ℝ)*((1664-2*(trim:ℝ))/(5793:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 268*((1664-2*(trim:ℝ))/(5793:ℝ)^2) := by gcongr; exact_mod_cast counted
      _ = _ := by ring
  have far := HalfJoint.weighted_prime_bound (J:=((2*hi:ℕ):ℝ)) (Y:=(Y:ℝ)) (b:=13) (by decide)
    (by rw [delta]; push_cast; linarith) R (fun p hp=>prime p (mem_filter.mp hp).1)
    (fun _ hp=>(mem_filter.mp hp).2)
  have far' : (∑ p∈R,w p) ≤ (1920-2*(trim:ℝ))/((5:ℝ)*8192) := by
    rw [delta] at far
    convert far using 1 <;> norm_num <;> ring
  have split : P=S∪R := by
    ext p
    simp only [mem_filter,mem_union,S,R]
    constructor
    · intro hp
      by_cases small : p<8192
      · exact Or.inl ⟨hp,small⟩
      · exact Or.inr ⟨hp,le_of_not_gt small⟩
    · rintro (⟨hp,_⟩|⟨hp,_⟩) <;> exact hp
  have disjoint : Disjoint S R := disjoint_left.mpr (fun _ left right =>
    (mem_filter.mp left).2.not_ge (mem_filter.mp right).2)
  change (∑ p∈P,w p) ≤ _
  rw [split,sum_union disjoint]
  exact add_le_add near far'

theorem square_loss_of_mass_bound {n lo hi trim denominator budget : ℕ} {mass : ℝ}
    (large : 511 ≤ n) (lower : 29504 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 31296)
    (row : InFiniteScore lo hi n)
    (positive : 0 < denominator) (floor : denominator ≤ hi-trim)
    (massNonneg : 0 ≤ mass)
    (massBound : squareSum 5793 (2*hi:ℕ) (hi-trim:ℕ) (2^HalfGreaves.cubeExponent hi) ≤ mass)
    (allowance : 2*(Grid.Q:ℝ)*mass/denominator ≤ budget) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-trim
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ (budget:ℝ)+1 := by
  intro T H Y
  have cube : n^2+2*n < (T+1)^3 :=
    (HalfGreaves.cube_bounds row).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have len := width_floor large (by omega : 1 ≤ lo) row
  have hH : (0:ℝ)<H := by exact_mod_cast (Nat.two_pow_pos ((lo-1)/128)).trans_le len
  have hy : (denominator:ℝ)≤Y := by exact_mod_cast floor
  have denominatorPos : (0:ℝ)<denominator := by exact_mod_cast positive
  have yPos : (0:ℝ)<Y := denominatorPos.trans_le hy
  have width : T*2^50≤H := by
    have bound : HalfGreaves.cubeExponent hi ≤ 163 := by
      unfold HalfGreaves.cubeExponent LegendreP2.Elementary.up
      omega
    unfold T
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show HalfGreaves.cubeExponent hi+50 ≤ (lo-1)/128
      by omega)).trans len
  have cubeFrac : (T:ℝ)/H ≤ 1/(2:ℝ)^50 := by
    apply (div_le_iff₀ hH).mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast width)
  have yh : (Y:ℝ)≤hi := by
    exact_mod_cast (Nat.sub_le hi trim)
  have endpoint : (Grid.Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ 1 := by
    have coeff : (3*(Y:ℝ)-(2*hi:ℕ))/Y ≤ 1 := (div_le_one yPos).mpr (by push_cast; linarith only [yh])
    calc
      _ = ((3*(Y:ℝ)-(2*hi:ℕ))/Y)*(4*(Grid.Q:ℝ)*((T:ℝ)/H)) := by ring
      _ ≤ 1*(4*(Grid.Q:ℝ)*((T:ℝ)/H)) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ ≤ 1*(4*(Grid.Q:ℝ)*(1/(2:ℝ)^50)) := by gcongr
      _ ≤ _ := by norm_num [Grid.Q]
  have main : 2*(Grid.Q:ℝ)/Y*squareSum 5793 (2*hi:ℕ) Y T ≤ budget := by
    calc
      _ ≤ 2*(Grid.Q:ℝ)/Y*mass := mul_le_mul_of_nonneg_left massBound (by positivity)
      _ = (2*(Grid.Q:ℝ)*mass)/Y := by ring
      _ ≤ (2*(Grid.Q:ℝ)*mass)/denominator := div_le_div_of_nonneg_left (by positivity) denominatorPos hy
      _ ≤ _ := allowance
  refine ⟨cube,?_⟩
  have split : (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y =
      2*(Grid.Q:ℝ)/Y*squareSum 5793 (2*hi:ℕ) Y T+(Grid.Q:ℝ)/H*(4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y := by
    field_simp [hH.ne',yPos.ne']
  rw [split]
  linarith only [main,endpoint]

theorem square_loss_of_floor_trim {n lo hi trim denominator budget : ℕ}
    (large : 511 ≤ n) (lower : 29504 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 31296)
    (row : InFiniteScore lo hi n) (trimCap : trim ≤ 832)
    (positive : 0 < denominator) (floor : denominator ≤ hi-trim)
    (allowance : 2*(Grid.Q:ℝ)*((268:ℝ)*(1664-2*(trim:ℝ))/5793^2 + (1920-2*(trim:ℝ))/(5*8192))/denominator ≤ budget) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-trim
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ (budget:ℝ)+1 := by
  have trimReal : (trim:ℝ) ≤ 832 := by exact_mod_cast trimCap
  exact square_loss_of_mass_bound large lower higher upper row positive floor (by linarith)
    (squareSum_bound_trim (by omega) trimCap) allowance

private theorem square_loss_of_floor {n lo hi denominator budget : ℕ}
    (large : 511 ≤ n) (lower : 29504 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 31296)
    (row : InFiniteScore lo hi n) (positive : 0 < denominator) (floor : denominator ≤ hi-472)
    (allowance : 2*(Grid.Q:ℝ)*((268:ℝ)*720/5793^2 + 976/(5*8192))/denominator ≤ budget) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-472
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ (budget:ℝ)+1 := by
  apply square_loss_of_floor_trim (trim:=472) large lower higher upper row (by decide) positive floor
  norm_num at allowance ⊢
  exact allowance

theorem square_loss_sharp_through31296 {n lo hi : ℕ}
    (large : 511 ≤ n) (lower : 30812 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 31296)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-472
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ 17200001 := by
  simpa only [Nat.cast_ofNat,show (17200000:ℝ)+1=17200001 by norm_num] using
    square_loss_of_floor (denominator:=30340) (budget:=17200000) large (by omega) higher upper row
      (by decide) (by omega) (by norm_num [Grid.Q])

theorem square_loss_sharp_first89 {n lo hi : ℕ}
    (large : 511 ≤ n) (lower : 30812 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 31168)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-472
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ 17200001 :=
  square_loss_sharp_through31296 large lower higher (by omega) row

theorem square_loss_bridge {n lo hi : ℕ}
    (large : 511 ≤ n) (lower : 29504 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 30812)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-472
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ 18000001 := by
  simpa only [Nat.cast_ofNat,show (18000000:ℝ)+1=18000001 by norm_num] using
    square_loss_of_floor (denominator:=29032) (budget:=18000000) large lower higher (by omega) row
      (by decide) (by omega) (by norm_num [Grid.Q])

theorem square_loss_first89 {n lo hi : ℕ}
    (large : 511 ≤ n) (lower : 30812 ≤ lo) (higher : lo ≤ hi) (upper : hi ≤ 31168)
    (row : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-472
    n^2+2*n < (T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*squareSum 5793 (2*hi:ℕ) Y T+4*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ 50000001 := by
  obtain ⟨cube,loss⟩ := square_loss_sharp_first89 large lower higher upper row
  exact ⟨cube,loss.trans (by norm_num)⟩

#print axioms square_loss_sharp_first89
#print axioms square_loss_sharp_through31296
#print axioms square_loss_bridge
#print axioms square_loss_first89

end OppermannP2.HalfTerminalQuadratic
