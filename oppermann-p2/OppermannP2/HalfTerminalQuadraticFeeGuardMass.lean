import OppermannP2.HalfTerminalQuadraticRebate800FeeData
import OppermannP2.HalfTerminalQuadraticHeadCostReplay

/-! The actual reciprocal-prime charge for a uniform triangular-row fee guard. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 Real
open Cutpoints (edge)
open MarkBuckets (bucket bucket_eq)
open PrimeMass (bin_eq)
open DusartReduction (D)
open CompressedTail (costWindow middleCharge)
open private costWindow_zero from OppermannP2.HalfTerminalQuadraticHeadCostReplay
open private edge_mono edge_loglog from OppermannP2.HalfTerminalQuadraticPrimeCost
open private start_eq from OppermannP2.HalfTerminalQuadraticCenteredCost
open private physical_bucket from OppermannP2.HalfTerminalQuadraticRowCost
open private split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

private def million : ℕ → ℕ := fun _ => 1000000

private theorem low_scaled : lowWordFromBank million=564587 := headCostCheck% 564587

private theorem middle_scaled : middleWord million=127886 := by
  have checked : costWindow (middleCharge million) 0 96=127886 := headCostCheck% 127886
  rw [costWindow_zero] at checked
  exact checked

theorem initial_reciprocal_mass : (∑ p ∈ bucket 1600 3200,(1:ℝ)/p) ≤ (692473:ℝ)/1000000 := by
  have scaled := bank_fee_total_of_suffix (Y:=3200) (suffix:=0) le_rfl million (by simp)
  rw [physical_bucket,lowWord_eq_bank,low_scaled,middle_scaled] at scaled
  have product : (1000000:ℝ)*(∑ p ∈ bucket 1600 3200,(1:ℝ)/p) ≤ 692473 := by
    rw [mul_sum]
    simpa only [million,mul_one_div,Nat.reduceAdd,Nat.cast_ofNat] using scaled
  linarith only [product]

private theorem upper_log : log ((30896:ℝ)/3200) ≤ 2.27 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 2.27) (by norm_num) 12)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

private theorem suffix_reciprocal_mass {Y : ℕ} (lower : 3200≤Y) (upper : Y≤30896) :
    (∑ p ∈ bucket 3200 Y,(1:ℝ)/p) ≤ 2.270066 := by
  have edgeOrder : edge (3200:ℕ) ≤ edge (Y:ℕ) := edge_mono (by exact_mod_cast lower)
  have mass : (∑ p ∈ bucket 3200 Y,(1:ℝ)/p) = centeredError Y+log ((Y:ℝ)/3200) := by
    rw [bucket_eq 3200 Y (by decide) (by omega),bin_eq (Nat.floor_mono edgeOrder)]
    have Ypos : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
    unfold centeredError D
    rw [←start_eq,edge_loglog (k:=Y) (by omega),edge_loglog (k:=3200) (by decide),Real.log_div Ypos.ne' (by norm_num)]
    ring
  have ticks : centeredUpperTicks Y≤66000000 := by
    unfold centeredUpperTicks
    split
    · decide
    · exact min_le_left _ _
  have drift : centeredError Y≤0.000066 := by
    refine (centered_error_upper lower).trans ?_
    have cast : (centeredUpperTicks Y:ℝ)≤66000000 := by exact_mod_cast ticks
    calc
      _ ≤ (66000000:ℝ)/centeredPrecision := div_le_div_of_nonneg_right cast (by positivity)
      _ = _ := by norm_num [centeredPrecision]
  have logCap : log ((Y:ℝ)/3200)≤2.27 := by
    apply le_trans (Real.log_le_log (by positivity) _) upper_log
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (by norm_num)
  rw [mass]
  linarith only [drift,logCap]

/-- Uniform over all fee rows, before multiplying by the integer guard. -/
theorem reciprocal_fee_mass {Y : ℕ} (lower : 3200≤Y) (upper : Y≤30896) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(1:ℝ)/p) ≤ 2.962539 := by
  rw [physical_bucket,split_bucket (b:=3200) (by decide) lower,sum_union (disjoint_bucket 1600 3200 Y)]
  linarith only [initial_reciprocal_mass,suffix_reciprocal_mass lower upper]

theorem uniform_fee_guard_three {Y guard : ℕ} (lower : 3200≤Y) (upper : Y≤30896) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(guard:ℝ)/p) ≤ ((guard*3:ℕ):ℝ) := by
  have volume := (reciprocal_fee_mass lower upper).trans (by norm_num : (2.962539:ℝ)≤3)
  calc
    _ = (guard:ℝ)*(∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(1:ℝ)/p) := by
      simp only [mul_sum,mul_one_div]
    _ ≤ (guard:ℝ)*3 := mul_le_mul_of_nonneg_left volume (by positivity)
    _ = _ := by simp

theorem centered_fee_total_with_guard_three {Y cap guard : ℕ} (lower : 3200≤Y) (upper : Y≤30896)
    (f : ℕ → ℕ) (budget : centeredMarkingWord Y f≤cap) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),
      ((f (FiniteSieve.smallScore p)+guard:ℕ):ℝ)/p) ≤ ((cap+guard*3:ℕ):ℝ) := by
  have old := (centered_bank_fee_total lower f).trans (by exact_mod_cast budget :
    (centeredMarkingWord Y f:ℝ)≤cap)
  have extra := uniform_fee_guard_three (guard:=guard) lower upper
  simp only [Nat.cast_add,add_div,sum_add_distrib]
  exact add_le_add old extra

#print axioms initial_reciprocal_mass
#print axioms reciprocal_fee_mass
#print axioms uniform_fee_guard_three
#print axioms centered_fee_total_with_guard_three

end OppermannP2.HalfTerminalQuadratic
