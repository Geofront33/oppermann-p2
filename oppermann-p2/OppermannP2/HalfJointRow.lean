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

noncomputable section

def grossWord (base hi Y : ℕ) : ℕ := base*(3*Y-2*hi)/Y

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
  let T := (2:ℕ)^HalfGreaves.cubeExponent hi
  let J : ℝ := ((2*hi:ℕ):ℝ)
  let normal := (Q:ℝ)/width n/Y
  have y : 0 < (Y:ℝ) := by exact_mod_cast yPos
  have Jcast : J = 2*(hi:ℝ) := by unfold J; push_cast; rfl
  have positive : 0 ≤ 3*(Y:ℝ)-J := by
    rw [Jcast]
    have casted : (2:ℝ)*hi ≤ 3*(Y:ℝ) := by exact_mod_cast lam
    linarith only [casted]
  have square := squareWords_sound (Q:=Q) large loBig widthBound bitsMin yPos yLe compatible row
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
  have realNet : (marks:ℝ)+squareWords lo hi bits Y Q < grossWord base hi Y := by
    exact_mod_cast margin
  refine holdsAt_of_debits (T:=T) (normalization:=normal) (B:=grossWord base hi Y)
    (D:=marks) (C:=squareWords lo hi bits Y Q) (by omega) (by positivity)
    square.1 y.le positive primeStart scoreCap (by unfold normal width; positivity) ?_ ?_ ?_ realNet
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
  · exact (le_of_eq (by unfold normal width J; ring)).trans square.2

#print axioms holdsAt_of_row_words

end
end OppermannP2.HalfJoint
