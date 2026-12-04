import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalDigits
import OppermannP2.HalfTerminalQuadraticStock64PrefixDecreaseVerified

/-! Read the signed A and B totals certified by the shared prefix scan. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns
open LegendreP2.Joint.PrimeSegments (scoreAt)

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 700000

private theorem noCarry : 2^81*prefixPrincipalWeightSum<PackedPrincipal.radix := by
  rw [sharedPrincipalWeightSum_eq]
  decide

def sharedPrincipalA (i : Fin 99) : ℤ :=
  (PackedPrincipal.digit principalBlocks.hard i.val:ℤ)-(principalBias:ℤ)*783819323892190746270315145698652819809125

def sharedPrincipalB (i : Fin 99) : ℤ :=
  (PackedPrincipal.digit principalBlocks.intercept i.val:ℤ)-(principalBias:ℤ)*783819323892190746270315145698652819809125

theorem sharedPrincipalA_eq (i : Fin 99) : sharedPrincipalA i = prefixPrincipalA i principalChoice := by
  let value (weight : ℕ) := (PackedPrincipal.digit principalBlocks.hard i.val:ℤ)-(principalBias:ℤ)*weight
  exact (congrArg value sharedPrincipalWeightSum_eq.symm).trans
    (principalDigit_eq (hard:=true) (packed:=principalBlocks.hard) principalBlocks.hard_checked noCarry i)

theorem sharedPrincipalB_eq (i : Fin 99) : sharedPrincipalB i = prefixPrincipalB i principalChoice := by
  let value (weight : ℕ) := (PackedPrincipal.digit principalBlocks.intercept i.val:ℤ)-(principalBias:ℤ)*weight
  exact (congrArg value sharedPrincipalWeightSum_eq.symm).trans
    (principalDigit_eq (hard:=false) (packed:=principalBlocks.intercept) principalBlocks.intercept_checked noCarry i)

private theorem last_sign : prefixPositive 5632 = true :=
  lateStockEq% "Prefix last numerator signs"

/-- Above the low contribution, the final score minimizes the raw numerator
for each row by the adjacent comparisons already used for its price bounds. -/
theorem prefixNumerator_nonneg_above_low (i : Fin 99) {k : ℕ} (first : 2816 ≤ k) (last : k ≤ 5632) :
    0 ≤ prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) := by
  let numerator (s : ℕ) := prefixNumerator (prefixPoint i s) s ((rowAt i).hi-400)
  have adjacent (s : ℕ) (lower : 2816 ≤ s) (upper : s < 5632) : numerator (s+1) ≤ numerator s := by
    by_cases early : s < 3200
    · exact prefixNumerator_quartet_adjacent i lower early
    · exact prefixNumerator_adjacent i (Nat.le_of_not_gt early) upper
  have later (d : ℕ) (inside : k+d ≤ 5632) : numerator (k+d) ≤ numerator k := by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have one := adjacent (k+d) (by omega) (by omega)
      exact one.trans (ih (by omega))
  have last_le := later (5632-k) (by omega)
  rw [Nat.add_sub_of_le last] at last_le
  exact (prefixNumerator_nonneg_of_check i last_sign).trans last_le

theorem principalNumerator_nonneg (i : Fin 99) (j : ℕ) (used : j < prefixPrincipalCount) :
    0 ≤ prefixNumerator (prefixPoint i (prefixPrincipalScore principalChoice j))
      (prefixPrincipalScore principalChoice j) ((rowAt i).hi-400) := by
  by_cases low : j < 1216
  · exact prefixNumerator_nonneg_of_check i (principalBlocks.low_positive j (Nat.zero_le _) used low)
  · have first : 2816 ≤ prefixPrincipalScore principalChoice j := by
      unfold prefixPrincipalScore
      rw [ite_eq_right low]
      split
      · unfold scoreAt
        omega
      · omega
    have last := (prefixPrincipalScore_bounds principalChoice_valid used).2
    exact prefixNumerator_nonneg_above_low i first (by omega)

#print axioms sharedPrincipalA_eq
#print axioms sharedPrincipalB_eq
#print axioms principalNumerator_nonneg

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
