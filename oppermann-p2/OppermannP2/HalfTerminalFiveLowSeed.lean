import OppermannP2.HalfTerminalFiveLowMarks
import OppermannP2.HalfTerminalFiveLowCounts
import OppermannP2.HalfTerminalFiveEarlyBudget
import OppermannP2.HalfTerminalFiveAffineSlice
import OppermannP2.HalfTerminalFiveUniformCost

/-! A low score row from the physical state at cutoff 128. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints HalfJoint
open SimdWords (digit)
open LegendreP2.Joint (marked squareWeight)
open LegendreP2.PrimeSquareDensity (smallPrimes)
open SievePointwise (halfSupport mem_halfSupport)
open HalfGreaves (peakWeight)
open HalfGreaves.Recurrence (multiples hardWeight)
open HalfTerminalQuadratic (TerminalCell)
open HalfTerminalQuadratic.HardReplay
open LegendreP2.Elementary (up)
open UniformCost (FeeTape)
open private rough_support from OppermannP2.HalfJointFee
open scoped Classical

set_option maxRecDepth 13000
set_option maxHeartbeats 2400000

noncomputable abbrev lowSeedPositive : ℕ := Through896.output.a

def lowTapeFee (tape : FeeTape) (k : ℕ) : ℕ :=
  if k < 896 then 0 else tape.get (k-896)

def checkLowSeedBlock (word : ℕ) (fees : FeeTape) (Y first count : ℕ) : Bool :=
  (List.range count).all fun i => decide ((Y-(first+i))*digit word i ≤ lowTapeFee fees (first+i)*Y)

theorem lowSeedFee_le_of_shared_block {anchor Y first count bank startAddr bankLength offset : ℕ}
    {tape : FeeTape} (sliced : affineWindow lowSeedPositive startAddr bankLength = bank)
    (aligned : startAddr+offset=referenceAddress anchor first)
    (within : offset+count≤bankLength)
    (check : checkLowSeedBlock (affineWindow bank offset count) tape Y first count = true)
    (live : 0 < Y) {k : ℕ} (start : first ≤ k) (endCell : k < first+count) :
    lowSeedFee anchor Y k ≤ lowTapeFee tape k := by
  have iFit : k-first < count := by omega
  have word := (List.all_eq_true.mp check) (k-first) (List.mem_range.mpr iFit)
  simp only [decide_eq_true_eq,Nat.add_sub_of_le start] at word
  have address : referenceAddress anchor first+(k-first)=referenceAddress anchor k := by
    unfold referenceAddress
    omega
  rw [digit_affineWindow iFit,←sliced,digit_affineWindow (by omega : offset+(k-first) < bankLength),
    ←Nat.add_assoc,aligned,address] at word
  unfold lowSeedFee lowHardReference up
  apply (ceilDiv_le_iff_le_mul live).mpr
  simpa only [Nat.mul_comm Y (lowTapeFee tape k)] using word

private theorem low_base_readout {n A lo : ℕ}
    (hard : Sound n A lo ((128:ℕ).primesBelow) Through896.output) :
    (lowBaseWord lo:ℝ) ≤ (Grid.Q:ℝ)/«width» n*∑ m∈halfSupport n A 128,peakWeight n A m := by
  have cell : TerminalCell lo ((128:ℕ).primesBelow) 1 (33536-lo) :=
    ⟨by decide,(Nat.sub_le _ _).trans (by decide),le_rfl,by simp,fun p _=>Nat.coprime_one_left p⟩
  have h := (hard cell).2
  have shape : hardMass Grid.Q n A 1 ((128:ℕ).primesBelow) =
      (Grid.Q:ℝ)/«width» n*∑ m∈halfSupport n A 128,peakWeight n A m := by
    rw [show (128:ℝ)=((128:ℕ):ℝ) by norm_num,rough_support,sum_filter]
    simp [hardMass,signed,sign,multiples,hardWeight,div_eq_mul_inv]
  simpa only [lowBaseWord,shape,neg_le_neg_iff,Int.cast_natCast] using h

private theorem low_start : (256:ℝ) < Greaves.score (128:ℕ) := by
  rw [show ((128:ℕ):ℝ)=(2:ℝ)^7 by norm_num,HalfGreaves.score_pow_two]
  norm_num

private theorem low_square_sum {hi T : ℕ} (height : 128 ≤ hi) :
    HalfJoint.squareSum 128 (2*hi:ℕ) (hi-128:ℕ) T ≤ 3869/(858:ℝ) := by
  let Y := hi-128
  have ycast : (Y:ℝ)=(hi:ℝ)-128 := Nat.cast_sub height
  have same : HalfJoint.squareSum 128 (2*hi:ℕ) Y T = HalfGreaves.squareSum 128 Y T := by
    unfold HalfJoint.squareSum HalfGreaves.squareSum
    apply sum_congr rfl
    intro p _
    unfold squareWeight HalfGreaves.squareDebit
    rw [show 3*(Y:ℝ)-((2*hi:ℕ):ℝ)=(Y:ℝ)-256 by rw [ycast]; push_cast; ring,
      show 2*(Y:ℝ)-((2*hi:ℕ):ℝ)+Greaves.score p=Greaves.score p-256 by
        rw [ycast]; push_cast; ring]
  rw [same]
  have old := HalfGreaves.physical_square_sum_bound (Y:=(Y:ℝ)) (b:=7) (T:=T) (by decide)
  norm_num at old
  exact old

def lowRepeatedWord (lo hi H₀ R₂ R₃ : ℕ) : ℕ :=
  repeatedWordAt 128 128 3869 858 lo hi H₀ (lowWheelCount 128 R₂) (lowWheelCount 128 R₃+1001)

private theorem low_repeat_loss {n A lo hi H₀ R₂ R₃ : ℕ}
    (lower : 1792 ≤ lo) (order : lo ≤ hi) (band : InFiniteScore lo hi n)
    (floorPos : 0 < H₀) (floorProof : (H₀+2)^128 ≤ 2^lo)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (fourthFit : R₃ < 128^2)
    (inside : ∀ m ∈ halfSupport n A 128, n^2 < m ∧ m < (n+1)^2) :
    (Grid.Q:ℝ)/«width» n/(hi-128:ℕ)*
      (netMass n A 128 (2*hi:ℕ) (hi-128:ℕ)-(hi-384:ℕ)*p2TentMass n A 128) ≤
      lowRepeatedWord lo hi H₀ R₂ R₃ := by
  have square (T : ℕ) := low_square_sum (T:=T) (by omega : 128 ≤ hi)
  apply repeated_word_at_sound_sub_p2_mass (z:=128) (trim:=128) (numerator:=3869) (denominator:=858)
    (by decide) (by omega) (by omega) order band low_start square (by decide)
    floorPos (width_of_power_floor band floorProof) cubeRoot fourthRoot
    (low_wheel_prime_count (by decide) _) ?_ (lowCubeCofactors 128 R₃)
    (fun _ hm _ qp bound div => low_cube_cofactor_mem fourthFit hm qp bound div)
    (low_cube_cofactor_count (by decide) _) inside
  apply (low_wheel_prime_count (by decide : 13 < 128) R₃).trans
  gcongr
  omega

private theorem low_score_cut {p : ℕ} (pp : p.Prime) (lower : 128 ≤ p) : 896 ≤ smallScore p := by
  by_contra! bad
  have high := (BuchstabTwoCut.score_lt_edge pp).mp bad
  have e : edge (896:ℕ) = 128 := by
    norm_num [edge,show (896:ℝ)/128=(7:ℕ) by norm_num,Real.rpow_natCast]
  rw [e] at high
  exact high.not_ge (by exact_mod_cast lower)

theorem count_at_of_low_seed {n lo hi H₀ R₂ R₃ cost reserve : ℕ}
    (lower : 1792 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 3328) (span : hi ≤ lo+128)
    (band : InFiniteScore lo hi n) (floorPos : 0 < H₀) (physicalWidth : (H₀+2)^128 ≤ 2^lo)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (fourthFit : R₃ < 128^2) (tape : FeeTape)
    (quoteBounds : ∀ k, 896 ≤ k → k < hi-128 → lowSeedFee (lo-1) (hi-128) k ≤ lowTapeFee tape k)
    (paid : lowMarksWord (lowTapeFee tape) ≤ cost)
    (room : cost+lowRepeatedWord lo hi H₀ R₂ R₃+reserve ≤ grossWord (lowBaseWord (lo-1)) hi (hi-128)) :
    ScaledTentCountAt reserve (hi-128) (hi-384) n := by
  let Y := hi-128
  let rebate := hi-384
  have nLarge : 511 ≤ n := by
    by_contra! small
    have pos : n+1 ≤ 2^9 := by omega
    have m := band.1.trans (Nat.pow_le_pow_left pos 128)
    rw [←pow_mul] at m
    have levels := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp m
    omega
  have nMin : 2 ≤ n := by omega
  have yPos : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by dsimp [Y]; omega)
  have rebateEq : 3*(Y:ℝ)-((2*hi:ℕ):ℝ)=(rebate:ℝ) := by
    dsimp [Y,rebate]
    push_cast [Nat.cast_sub (by omega : 128≤hi),Nat.cast_sub (by omega : 384≤hi)]
    ring
  have nom : 3*Y-2*hi=rebate := by dsimp [Y,rebate]; omega
  have baseRounding : (grossWord (lowBaseWord (lo-1)) hi Y:ℝ) ≤
      (lowBaseWord (lo-1):ℝ)*rebate/Y := by
    apply (le_div_iff₀ yPos).mpr
    exact_mod_cast (show grossWord (lowBaseWord (lo-1)) hi Y * Y ≤ lowBaseWord (lo-1)*rebate by
      rw [grossWord,nom]
      exact Nat.div_mul_le_self _ _)
  refine scaledCounts_of_repeated_debits (z:=128) nMin yPos rebateEq room ?_ ?_ ?_
  · intro A _
    have hard : Sound n A (lo-1) ((128:ℕ).primesBelow) Through896.output :=
      @low_window_hard_of_width_score n A (lo-1) (by omega)
        (by simpa only [halfRadius] using half_length_score nLarge (by omega : 1 ≤ lo) band.1)
    have coarse := low_base_readout hard
    exact baseRounding.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right coarse (Nat.cast_nonneg rebate)) yPos.le)
  · intro A _
    have paidReal : (lowMarksWord (lowTapeFee tape):ℝ) ≤ cost := Nat.cast_le.mpr paid
    refine (low_mark_readout (n:=n) (A:=A) (J:=2*hi) (Y:=Y) (by dsimp [Y]; omega)
      (lowTapeFee tape) (fun m hm => (Nat.zero_le _).trans_lt (mem_halfSupport.mp hm).1.1) ?_).trans paidReal
    intro p prime cut top
    have active := (BuchstabTwoCut.score_lt_edge prime).mpr top
    have quote := quote_low_seed_at_shifted_anchor (A:=A) nLarge (by omega) (by omega) (by omega)
      band prime cut top (by unfold referenceAddress HalfTerminalQuadratic.terminalHigh Y at *; omega)
    have funded : lowSeedFee (lo-1) (hi-128) (smallScore p) ≤ lowTapeFee tape (smallScore p) :=
      quoteBounds _ (low_score_cut prime cut) active
    exact quote.trans (Nat.cast_le.mpr funded)
  · intro A _ inside
    exact low_repeat_loss lower order band floorPos physicalWidth cubeRoot fourthRoot fourthFit inside

theorem holdsAt_of_low_seed {n lo hi H₀ R₂ R₃ cost : ℕ}
    (lower : 1792 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 3328) (span : hi ≤ lo+128)
    (band : InFiniteScore lo hi n) (floorPos : 0 < H₀) (physicalWidth : (H₀+2)^128 ≤ 2^lo)
    (cubeRoot : 2^(2*hi) < (R₂+1)^(128*3)) (fourthRoot : 2^(2*hi) < (R₃+1)^(128*4))
    (fourthFit : R₃ < 128^2) (tape : FeeTape)
    (quoteBounds : ∀ k, 896 ≤ k → k < hi-128 → lowSeedFee (lo-1) (hi-128) k ≤ lowTapeFee tape k)
    (paid : lowMarksWord (lowTapeFee tape) ≤ cost)
    (positive : cost+lowRepeatedWord lo hi H₀ R₂ R₃ < grossWord (lowBaseWord (lo-1)) hi (hi-128)) :
    HoldsAt n := by
  have count := count_at_of_low_seed (reserve:=1) lower order upper span band floorPos
    physicalWidth cubeRoot fourthRoot fourthFit tape quoteBounds paid positive
  have widthPos : 0 < 2*halfRadius n := floorPos.trans_le (width_of_power_floor band physicalWidth)
  exact count.holdsAt (by
    simpa only [one_mul] using Nat.mul_pos widthPos (show 0 < hi-128 by omega))

abbrev LowCountAt := TentCountAt

theorem low_count_rescale {divisor n h reserve : ℕ}
    (pos : 0 < reserve*(h-128)) (ratio : 2*Grid.Q*(h-384) ≤ divisor*reserve*(h-128))
    (bounds : ScaledTentCountAt reserve (h-128) (h-384) n) : LowCountAt divisor n :=
  TentCountAt.of_scaled pos ratio bounds

#print axioms lowSeedFee_le_of_shared_block
#print axioms count_at_of_low_seed
#print axioms holdsAt_of_low_seed

end OppermannP2.HalfTerminalFive
