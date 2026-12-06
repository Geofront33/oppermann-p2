import OppermannP2.HalfTerminalFiveHard
import OppermannP2.HalfTerminalFiveSquare
import OppermannP2.HalfJointRow

/-! A five-column row witness from the actual hard word and marked debit. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (score)
open LegendreP2.Joint (marked)
open HalfGreaves (peakWeight)
open HalfGreaves.Recurrence (multiples hardWeight)
open HalfTerminalQuadratic (TerminalCell)
open SievePointwise (halfSupport)
open private rough_support from OppermannP2.HalfJointFee

set_option maxRecDepth 60000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 41000

noncomputable def baseWord (lo : ℕ) : ℕ :=
  SimdWords.digit HalfTerminalQuadratic.HardReplay.Through1664.output.b (33536-lo)

private theorem base_readout {n A lo : ℕ}
    (hard : HalfTerminalQuadratic.HardReplay.Sound n A lo ((8192:ℕ).primesBelow)
      HalfTerminalQuadratic.HardReplay.Through1664.output) :
    (baseWord lo:ℝ) ≤ (Grid.Q:ℝ)/width n*∑ m∈halfSupport n A 8192,peakWeight n A m := by
  have cell : TerminalCell lo ((8192:ℕ).primesBelow) 1 (33536-lo) :=
    ⟨by decide, (Nat.sub_le _ _).trans (by decide),le_rfl,by simp,fun p _ => Nat.coprime_one_left p⟩
  have h := (hard cell).2
  have shape : hardMass Grid.Q n A 1 ((8192:ℕ).primesBelow) =
      (Grid.Q:ℝ)/width n*∑ m∈halfSupport n A 8192,peakWeight n A m := by
    rw [show (8192:ℝ)=((8192:ℕ):ℝ) by norm_num,rough_support,sum_filter]
    simp [hardMass,signed,sign,multiples,hardWeight,div_eq_mul_inv]
  simpa only [baseWord,shape,neg_le_neg_iff,Int.cast_natCast] using h

/-- The terminal marked debits and the integer comparison suffice for the
two physical witnesses. The hard cutoff and repeated-factor allowance here
are already supplied by checked theorems. -/
theorem holdsAt_of_marked_debit_at_anchor {n lo hi anchor bits cost : ℕ}
    (basic : 511 ≤ n) (lower : 1 ≤ lo) (upper : 1248 ≤ hi)
    (separation : HalfGreaves.cubeExponent hi+bits ≤ (lo-1)/128)
    (band : InFiniteScore lo hi n)
    (hard : ∀ A, A=n^2 ∨ A=n*(n+1) →
      HalfTerminalQuadratic.HardReplay.Sound n A anchor ((8192:ℕ).primesBelow)
        HalfTerminalQuadratic.HardReplay.Through1664.output)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 8192,peakWeight n A m*
        marked (2*hi:ℕ) (hi-416:ℕ) m)/(hi-416:ℕ) ≤ cost)
    (positive : cost+squareWordAt bits (hi-416)<grossWord (baseWord anchor) hi (hi-416)) :
    HoldsAt n := by
  let T := (2:ℕ)^HalfGreaves.cubeExponent hi
  let Y := hi-416
  let J := 2*hi
  let normal := (Grid.Q:ℝ)/width n/Y
  let base := grossWord (baseWord anchor) hi Y
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by dsimp [Y]; omega)
  have rebate : (J:ℝ)-2*Y=832 := by
    unfold J Y
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 416≤hi)]
    push_cast
    ring
  have start : (J:ℝ)-2*Y ≤ score 8192 := by
    rw [rebate]
    have h := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤8192)
    rw [HalfGreaves.score_pow_two] at h
    norm_num at h
    exact (by norm_num : (832:ℝ)≤1024).trans h
  have nonneg : 0 ≤ 3*(Y:ℝ)-J := by
    have room : J ≤ 3*Y := by dsimp [J,Y]; omega
    exact sub_nonneg.mpr (by exact_mod_cast room)
  have height : score (n^2+2*n:ℕ) ≤ (J:ℝ) := by
    apply (HalfGreaves.score_le_iff_pow_le (by omega : 0<n^2+2*n)).mpr
    calc
      _ ≤ ((n+1)^2)^128 := Nat.pow_le_pow_left (by nlinarith) _
      _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
      _ ≤ ((2:ℕ)^hi)^2 := Nat.pow_le_pow_left band.2 _
      _ = 2^J := by unfold J; rw [←pow_mul,Nat.mul_comm hi]
  have squares := square_loss_at_width basic lower (by omega) separation band
  have realMargin : (cost:ℝ)+(squareWordAt bits Y:ℝ) < base := by exact_mod_cast positive
  refine holdsAt_of_debits (T:=T) (normalization:=normal) (B:=base) (D:=cost) (C:=(squareWordAt bits Y:ℝ))
    (by omega) (by norm_num : (0:ℝ)<8192) squares.1 ypos.le nonneg start height
    (by unfold normal width; positivity) ?_ ?_ ?_ realMargin
  · intro A side
    have h := base_readout (hard A side)
    have whole : J≤3*Y := by dsimp [J,Y]; omega
    have rounding : (base:ℝ)*Y ≤ (baseWord anchor:ℝ)*(3*Y-J) := by
      have h := Nat.div_mul_le_self (baseWord anchor*(3*Y-J)) Y
      change (base:ℕ)*Y≤baseWord anchor*(3*Y-J) at h
      have cast : (base:ℝ)*Y ≤ ((baseWord anchor*(3*Y-J):ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul,Nat.cast_sub whole] at cast
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using cast
    have physical := mul_le_mul_of_nonneg_right h (div_nonneg nonneg ypos.le)
    calc
      _ ≤ (baseWord anchor:ℝ)*(3*Y-J)/Y := (le_div_iff₀ ypos).mpr rounding
      _ = (baseWord anchor:ℝ)*((3*Y-J)/Y) := mul_div_assoc ..
      _ ≤ _ := physical
      _ = _ := by dsimp [normal]; ring
  · intro A side
    exact (le_of_eq (by unfold normal J Y; ring)).trans (debit A side)
  · exact (le_of_eq (by unfold normal width J; ring)).trans squares.2

theorem holdsAt_of_marked_debit {n lo hi cost : ℕ}
    (lower : 25984 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 29504)
    (band : InFiniteScore lo hi n)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 8192,peakWeight n A m*
        marked (2*hi:ℕ) (hi-416:ℕ) m)/(hi-416:ℕ) ≤ cost)
    (positive : cost+squareWord (hi-416)<grossWord (baseWord lo) hi (hi-416)) : HoldsAt n := by
  have large : (2:ℕ)^60 ≤ n := by
    by_contra! tooSmall
    have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt tooSmall) 128
    rw [←pow_mul] at h
    exact (lt_irrefl _) ((Nat.pow_lt_pow_right (by decide) (show 60*128<lo by omega)).trans_le
      (band.1.trans h))
  have basic : 511 ≤ n := (by decide : 511≤2^60).trans large
  have cube : HalfGreaves.cubeExponent hi ≤ 154 := by
    unfold HalfGreaves.cubeExponent Elementary.up
    omega
  refine holdsAt_of_marked_debit_at_anchor (anchor:=lo) (bits:=45) basic (by omega) (by omega)
    (by omega : HalfGreaves.cubeExponent hi+45 ≤ (lo-1)/128) band ?_ debit ?_
  · intro A _
    exact half_window_hard large (by omega) band
  · simpa only [squareWordAt,squareWord,
      show Elementary.up (4*Grid.Q) (2^45)=1 by decide] using positive

#print axioms holdsAt_of_marked_debit
#print axioms holdsAt_of_marked_debit_at_anchor

end OppermannP2.HalfTerminalFive
