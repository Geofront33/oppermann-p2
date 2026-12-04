import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalScan

/-! Read the checked low-score prime-mass bank once per principal page. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open LegendreP2.FiniteSieve
open LegendreP2.Greaves.Bank (span)
open private packedScore coeff from OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalScan
open private bankFee sum_bank reciprocal_scores_unique from OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 65000

private theorem scanPrincipal_sum (hard : Bool) (first count : ℕ) :
    scanPrincipal hard first count = ∑ j ∈ range count, packedScore hard (first+j) := by
  induction count generalizing first with
  | zero => simp [scanPrincipal]
  | succ count ih =>
    rw [scanPrincipal, ih, Finset.sum_range_succ', Nat.add_zero]
    simp only [Nat.add_right_comm first 1]
    exact Nat.add_comm _ _

private def lowCharge (hard : Bool) (k mass : ℕ) : ℕ :=
  (mass*prefixPrincipalBankFactor)*prefixPack k (coeff hard k)

private def lowScan (hard : Bool) (first count : ℕ) : ℕ :=
  (SimdReciprocal.allBins.map (bankFee (1600+first) (1600+first+count) (lowCharge hard))).sum

private theorem lowScan_eq (hard : Bool) {first count : ℕ} (fits : first+count ≤ 1216) :
    lowScan hard first count = scanPrincipal hard first count := by
  calc
    lowScan hard first count = ∑ k ∈ Ico (1600+first) (1600+first+count),
        lowCharge hard k (span k (k+1) SimdReciprocal.allBins).2 :=
      (sum_bank _ _ (lowCharge hard) (fun k => by simp [lowCharge]) _ reciprocal_scores_unique).symm
    _ = ∑ j ∈ range count, packedScore hard (first+j) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      apply sum_congr rfl
      intro j hj
      have active : first+j < 1216 := by have := mem_range.mp hj; omega
      simp only [lowCharge, packedScore, principalScore, prefixPrincipalScore, prefixPrincipalWeight,
        if_pos active, LegendreP2.Greaves.Bank.numbers, Nat.add_assoc]
    _ = scanPrincipal hard first count := (scanPrincipal_sum hard first count).symm

def fastScanPrincipal (hard : Bool) (first count : ℕ) : ℕ :=
  if first < 1216 then
    let low := min count (1216-first)
    lowScan hard first low + scanPrincipal hard (first+low) (count-low)
  else scanPrincipal hard first count

theorem fastScanPrincipal_eq (hard : Bool) (first count : ℕ) :
    fastScanPrincipal hard first count = scanPrincipal hard first count := by
  unfold fastScanPrincipal
  split
  · rename_i early
    let low := min count (1216-first)
    have lower : low ≤ count := min_le_left ..
    have upper : low ≤ 1216-first := min_le_right ..
    change lowScan hard first low + scanPrincipal hard (first+low) (count-low) = _
    rw [lowScan_eq hard (show first+low ≤ 1216 by omega), ← scanPrincipal_append,
      Nat.add_sub_of_le lower]
  · rfl

#print axioms fastScanPrincipal_eq

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
