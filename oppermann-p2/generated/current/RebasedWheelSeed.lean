import Wheel30030Checkpoint1000
import SplitWheelSuffix4442
import SplitWheelAddress34048

/-! A larger finite scoring range uses the same certified physical wheel.
The new cells only require an inequality between two radius ratios. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased

open Finset LegendreP2
open FiniteSieve (scored_iff)
open FiniteSieve.SimdWords (digit)
open HalfJoint (width hardMass signed)
open HalfGreaves.Recurrence (actual_mass softMass hardWeight)
open HalfTerminalSharedWheel (absolute_grid_ratio classes_of_prime_product normalized)
open HalfTerminalSharedWheel.Split (addressCheck address_sound initialWords stop suffixCheck)
open HalfTerminalSharedWheel.Period30030 (fixedAddress ratio)
open Greaves.Wheel
open private edge_pow from LegendreP2.FiniteGroups

noncomputable section

structure Cell (reference lower : ℕ) (P : Finset ℕ) (d s : ℕ) : Prop where
  modulus_pos : 0 < d
  live : s ≤ reference+511
  starts : reference-lower ≤ s
  score : d^128 ≤ 2^(s-(reference-lower))
  coprime : ∀ p∈P, d.Coprime p

private theorem edge_le_width {n lower : ℕ} (length : (2:ℕ)^lower ≤ (width n)^128) :
    Cutpoints.edge (lower:ℝ) ≤ width n := by
  have edgePos : 0 ≤ Cutpoints.edge (lower:ℝ) := by unfold Cutpoints.edge; positivity
  have widthPos : 0 ≤ width n := by unfold width; positivity
  apply (pow_le_pow_iff_left₀ edgePos widthPos (by decide : 128 ≠ 0)).mp
  rw [edge_pow]
  exact_mod_cast length

theorem Cell.relative_modulus {reference lower n d s : ℕ} {P : Finset ℕ}
    (cell : Cell reference lower P d s) (fit : lower ≤ reference)
    (length : (2:ℕ)^lower ≤ (width n)^128) :
    (d:ℝ)/(width n:ℝ) ≤ Cutpoints.edge ((s:ℝ)-reference) := by
  have edgePos : 0 < Cutpoints.edge (lower:ℝ) := by unfold Cutpoints.edge; positivity
  have edgeLe : Cutpoints.edge (lower:ℝ) ≤ (width n:ℝ) := edge_le_width length
  let u := s-(reference-lower)
  have first := div_le_div_of_nonneg_left (Nat.cast_nonneg d) edgePos edgeLe
  have next := div_le_div_of_nonneg_right ((scored_iff d u).mp cell.score) edgePos.le
  refine (first.trans next).trans_eq ?_
  unfold Cutpoints.edge
  rw [←Real.rpow_sub (by norm_num : 0<(2:ℝ))]
  congr 1
  unfold u
  push_cast [Nat.cast_sub cell.starts,Nat.cast_sub fit]
  ring

def wheelAddress (shift s : ℕ) : ℕ := s-shift

theorem wheelAddress_live {shift s : ℕ} (live : s ≤ 33536+shift+511) :
    wheelAddress shift s ≤ terminalHigh := by
  unfold wheelAddress terminalHigh
  omega

theorem edge_rebased_le (shift s : ℕ) :
    Cutpoints.edge ((s:ℝ)-(33536+shift:ℕ)) ≤
      Cutpoints.edge ((wheelAddress shift s:ℕ)-33536:ℝ) := by
  have translate : s ≤ wheelAddress shift s+shift := by unfold wheelAddress; omega
  have cast : (s:ℝ) ≤ (wheelAddress shift s:ℝ)+shift := by exact_mod_cast translate
  unfold Cutpoints.edge
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The two seed words at the shifted address can be reused at any enlarged reference.
To the left of the original table, this reads the certified long-radius word at zero. -/
theorem wheel_seed_sound {shift lower n A d s : ℕ}
    (fit : lower ≤ 33536+shift) (length : (2:ℕ)^lower ≤ (width n)^128)
    (cell : Cell (33536+shift) lower {2,3,5,7,11,13} d s) :
    hardMass Grid.Q n A d {2,3,5,7,11,13} ≤ (digit initialWords.a (wheelAddress shift s):ℝ) ∧
      -hardMass Grid.Q n A d {2,3,5,7,11,13} ≤ -(digit initialWords.b (wheelAddress shift s):ℝ) := by
  let p : Finset ℕ := {2,3,5,7,11,13}
  let t := wheelAddress shift s
  have tLive : t ≤ terminalHigh := wheelAddress_live cell.live
  have tested : addressCheck t=true := by
    by_cases fixed : t ≤ fixedAddress
    · exact HalfTerminalSharedWheel.Split.fixedAddressCheck fixed
    · exact SplitWheelAddress34048.covered t (lt_of_not_ge fixed) (Nat.lt_succ_of_le tLive)
  have root : 0<ratio t ∧ (t<28032 ∨ (2:ℕ)^(t-28032) ≤ (ratio t)^128) := by
    have checked := tested
    rw [addressCheck,Bool.and_eq_true] at checked
    exact of_decide_eq_true checked.1
  have edgePos : 0 < Cutpoints.edge (lower:ℝ) := by unfold Cutpoints.edge; positivity
  have Hpos : 0 < (width n:ℝ) := edgePos.trans_le (edge_le_width length)
  have rpos : 0 < (halfRadius n:ℝ) := by push_cast [width] at Hpos; linarith
  have dp : 0 < (d:ℝ) := by exact_mod_cast cell.modulus_pos
  have rel := (cell.relative_modulus fit length).trans (edge_rebased_le shift s)
  have massRatio : (Grid.Q:ℝ)*((d:ℝ)/width n) ≤ ratio t :=
    (mul_le_mul_of_nonneg_left rel (Nat.cast_nonneg _)).trans
      (absolute_grid_ratio root.1 root.2)
  have cutoff : (Grid.Q:ℝ) ≤ 2*((halfRadius n:ℝ)/d)*ratio t := by
    have merged : (Grid.Q:ℝ)*d/width n ≤ ratio t := by rw [mul_div_assoc]; exact massRatio
    have scaled := (div_le_iff₀ Hpos).mp merged
    rw [show 2*((halfRadius n:ℝ)/d)*ratio t=2*(halfRadius n:ℝ)*ratio t/d by ring,le_div_iff₀ dp]
    push_cast [width] at scaled
    linarith only [scaled]
  have primes : ∀ q∈p, q.Prime := by intro q hq; fin_cases hq <;> decide
  have prod : ∏ q ∈ p,q=30030 := by decide
  have divides (q : ℕ) (hq : q∈p) : q ∣ 30030 := by rw [←prod]; exact dvd_prod_of_mem _ hq
  have physical := actual_mass (a:=A) rpos cell.modulus_pos (by decide) p divides primes cell.coprime
  rw [classes_of_prime_product p primes prod] at physical
  have massEq : hardMass Grid.Q n A d p =
      normalized 30030 ((halfRadius n:ℝ)/d) (((A+halfRadius n:ℕ):ℝ)/d) := by
    have scaled : hardMass Grid.Q n A d p =
        (Grid.Q:ℝ)*softMass (SieveMass.halfInterval n A) (width n) d (hardWeight n A p) := by
      unfold hardMass signed softMass
      simp only [FiniteSieve.sign,ite_true,one_mul]
      ring
    rw [scaled,physical]
    unfold normalized
    ring
  have bounds := address_sound Wheel30030Checkpoint1000.covered
    (fun j start finish => SplitWheelSuffix4442.covered j start (Nat.lt_succ_of_le finish))
    tested (c:=(((A+halfRadius n:ℕ):ℝ)/d)) (div_pos rpos dp) cutoff
  change hardMass Grid.Q n A d p ≤ _ ∧ -hardMass Grid.Q n A d p ≤ _
  rw [massEq]
  exact ⟨bounds.2,neg_le_neg bounds.1⟩

#print axioms wheel_seed_sound

end
end OppermannP2.HalfTerminalQuadratic.Rebased
