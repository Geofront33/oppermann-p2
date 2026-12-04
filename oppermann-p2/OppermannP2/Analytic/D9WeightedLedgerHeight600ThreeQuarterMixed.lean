import OppermannP2.Analytic.D9WeightedLedger600ThreeQuarterMixed
import OppermannP2.Analytic.D9CoarseWeightedShiftedHeight
import OppermannP2.Analytic.D9DualQuarterEnvelope

/-! Use the score-2403 weighted spatial ledger at each later quarter score. -/

namespace OppermannP2.D9Terminal.H600ThreeQuarterMixed

open Finset Real BrunBudget D9CoarseProfile
open BrunMarkedAdapter (sieveSign)
open HighMarkedRosser (upperModuli weight)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord)
open private skip method method_early method_valid level_lower from OppermannP2.Analytic.D9WeightedLedger600ThreeQuarterMixed

set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option Elab.async false
attribute [local irreducible] weightedDebit

noncomputable def weightedSpatialAt (a i : ℕ) : ℕ := quarterSpatialWord (a-2403) (weightedDebit i) 0

private theorem weightedDebit_height {n A i a : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2403≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 64 273) :
    |halfTentRectangle n A (upperModuli 256 (level i)) (primesInBit anchor i) sieveSign (weight 1174)| ≤
      heightDecay 2403 a*value (weightedDebit i)*halfTableVolume n 256 := by
  let density := supportWord physicalProfile ((level i+3)/4) (level i)
  have density_sound (r : ℕ) (hr : r∈Icc 0 (lastBit (level i))) :
      ((moduliInBit anchor (level i) r).card:ℝ) ≤ value (density r)*(2:ℝ)^r := by
    have live : r<(level i+3)/4-2 := by
      have bit := (mem_Icc.mp hr).2
      have lower := level_lower hi
      unfold lastBit at bit
      omega
    exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
      physicalProfile (fun _ lo up => physical_support CompactThetaCount.theta4 lo up (profile_level_fit i))
  have index : 47 ≤ i := (by decide : 47 ≤ 64).trans (mem_Ico.mp hi).1
  have bound := @shifted_weighted_marked_sound_height anchor n A i (level i) 2403 a
    CompactThetaCount.theta4 (by decide) hn side later score
    (show i∈anchor.bits from hi) index (level_lower hi) density (method i) density_sound
    (fun r _ => method_valid i r)
  have same : shiftedWeightedMarkedWord anchor i (level i) density (method i) = weightedDebit i := by
    unfold weightedDebit
    exact (shiftedWeightedMarkedWordWithEarly_eq (skip:=skip i) (methods:=method i)
      (show skip i≤lastBit (level i)+1 from min_le_left _ _) (fun _ h => method_early h)).symm
  rwa [same] at bound

private theorem weightedDecay_word (a w : ℕ) (later : 2403≤a) :
    heightDecay 2403 a * value w ≤ value (quarterSpatialWord (a-2403) w 0) := by
  have slow : heightDecay 2403 a ≤ quarterSlowRatio^(a-2403) := by
    unfold heightDecay
    rw [←Nat.cast_sub later]
    exact (dual_quarter_power_bounds (a-2403)).1
  apply (mul_le_mul_of_nonneg_right slow (show 0 ≤ value w by unfold value; positivity)).trans
  unfold value
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound := (quarterSpatialWord_bounds (a-2403) w 0).1
  simpa only [Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_comm] using bound

theorem weightedSpatialAt_sound {n A i a : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2403≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 64 273) :
    |halfTentRectangle n A (upperModuli 256 (level i)) (primesInBit anchor i) sieveSign (weight 1174)| ≤
      value (weightedSpatialAt a i)*halfTableVolume n 256 :=
  (weightedDebit_height hn side later score hi).trans (mul_le_mul_of_nonneg_right
    (weightedDecay_word a (weightedDebit i) later) (D9Terminal.volume_nonneg anchor n))

private theorem only_slow_words {ι : Type*} (marks : Finset ι) (word : ι→ℕ)
    (d cap rounding : ℕ) (total : (∑ i∈marks,word i) ≤ cap) (count : 2*marks.card=rounding) :
    ((∑ i∈marks,quarterSpatialWord d (word i) 0:ℕ):ℝ) ≤
      (cap:ℝ)*quarterSlowRatio^d+rounding := by
  have cap_bound : (∑ i∈marks,(word i + (fun _ : ι => (0:ℕ)) i:ℕ)) ≤ cap := by
    simpa only [add_zero] using total
  have charge := sum_quarterSpatialWord_le marks word (fun _ => 0) d cap 0 cap_bound (Nat.zero_le _)
  have rounds : (2:ℝ)*(marks.card:ℝ)=rounding := by exact_mod_cast count
  simpa only [Nat.cast_zero,sub_zero,zero_mul,add_zero,rounds] using charge

theorem weightedSpatialAt_total (a : ℕ) :
    ((∑ i∈Ico 64 273,weightedSpatialAt a i:ℕ):ℝ) ≤
      (89856988115:ℝ)*quarterSlowRatio^(a-2403)+418 :=
  only_slow_words (Ico 64 273) weightedDebit (a-2403) 89856988115 418
    (Nat.le_of_eq weightedDebit_total) (by decide)

#print axioms weightedSpatialAt_sound
#print axioms weightedSpatialAt_total

end OppermannP2.D9Terminal.H600ThreeQuarterMixed
