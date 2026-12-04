import OppermannP2.Analytic.Stock64GroupedHeadReduction
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalTotals
import OppermannP2.HalfTerminalQuadraticStock64PrefixVariation
import OppermannP2.HalfTerminalQuadraticStock64PrefixDecreaseVerified

/-! Join the verified shared principal and variation bounds to the 99-row bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option exponentiation.threshold 45000

private abbrev commonWeight : ℕ := 783819323892190746270315145698652819809125

private def sharedPrefixCap (i : Fin 99) : ℕ :=
  prefixPrincipalCap ((rowAt i).hi-400) (sharedPrincipalA i) (sharedPrincipalB i) commonWeight+
    prefixVariationCap i

private def budgetCheck (index : ℕ) : Bool :=
  if live : index < 99 then decide (sharedPrefixCap ⟨index,live⟩ ≤ archivedPrefixAllowance ⟨index,live⟩)
  else false

private def CheckedRows (first last : ℕ) : Prop :=
  ∀ i, first ≤ i → i < last → budgetCheck i = true

private theorem checkedRows_of_range (first count : ℕ)
    (checked : (List.range' first count).all budgetCheck = true) : CheckedRows first (first+count) := by
  intro i start stop
  exact List.all_eq_true.mp checked i (List.mem_range'_1.mpr ⟨start,stop⟩)

private theorem CheckedRows.append {first middle last : ℕ}
    (left : CheckedRows first middle) (right : CheckedRows middle last) : CheckedRows first last := by
  intro i start stop
  by_cases early : i < middle
  · exact left i start early
  · exact right i (Nat.le_of_not_gt early) stop

private theorem page0 : CheckedRows 0 11 :=
  checkedRows_of_range 0 11 (lateStockEq% "Shared prefix budgets 0 to 10")

private theorem page1 : CheckedRows 11 22 :=
  checkedRows_of_range 11 11 (lateStockEq% "Shared prefix budgets 11 to 21")

private theorem page2 : CheckedRows 22 33 :=
  checkedRows_of_range 22 11 (lateStockEq% "Shared prefix budgets 22 to 32")

private theorem page3 : CheckedRows 33 44 :=
  checkedRows_of_range 33 11 (lateStockEq% "Shared prefix budgets 33 to 43")

private theorem page4 : CheckedRows 44 55 :=
  checkedRows_of_range 44 11 (lateStockEq% "Shared prefix budgets 44 to 54")

private theorem page5 : CheckedRows 55 66 :=
  checkedRows_of_range 55 11 (lateStockEq% "Shared prefix budgets 55 to 65")

private theorem page6 : CheckedRows 66 77 :=
  checkedRows_of_range 66 11 (lateStockEq% "Shared prefix budgets 66 to 76")

private theorem page7 : CheckedRows 77 88 :=
  checkedRows_of_range 77 11 (lateStockEq% "Shared prefix budgets 77 to 87")

private theorem page8 : CheckedRows 88 99 :=
  checkedRows_of_range 88 11 (lateStockEq% "Shared prefix budgets 88 to 98")

private theorem allChecked : CheckedRows 0 99 :=
  page0
    |>.append page1
    |>.append page2
    |>.append page3
    |>.append page4
    |>.append page5
    |>.append page6
    |>.append page7
    |>.append page8

theorem archived_prefix_budget (i : Fin 99) : prefixSubtotal i ≤ archivedPrefixAllowance i := by
  have raw := allChecked i.val (Nat.zero_le _) i.isLt
  rw [budgetCheck, dite_eq_left i.isLt] at raw
  have budget : sharedPrefixCap i ≤ archivedPrefixAllowance i := of_decide_eq_true raw
  have main := prefixPrincipal_le i principalChoice principalChoice_valid
    (principalChoice_domination i) (principalNumerator_nonneg i)
  rw [←sharedPrincipalA_eq i, ←sharedPrincipalB_eq i, sharedPrincipalWeightSum_eq] at main
  have variation := prefix_variation_bound i (fun _ lower upper => prefixFee_adjacent i lower upper)
  rw [prefixSubtotal_split]
  exact (Nat.add_le_add main variation).trans budget
theorem stock64_target : Target := target_of_archived_prefix_charge archived_prefix_budget

#print axioms archived_prefix_budget
#print axioms stock64_target

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

namespace OppermannP2

/-- Each open half interval contains a prime or a product of two distinct primes.
The finite bridge uses 99 height rows. -/
theorem oppermann_p2 : Target := HalfTerminalQuadratic.ExtendedCover.Stock64.stock64_target

/-- Explicit name for the 99-row proof. -/
theorem oppermann_p2_stock64 : Target := oppermann_p2

#print axioms oppermann_p2

end OppermannP2
