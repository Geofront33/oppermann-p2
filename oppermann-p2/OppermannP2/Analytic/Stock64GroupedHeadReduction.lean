import OppermannP2.Analytic.Stock64TargetReduction
import OppermannP2.HalfTerminalQuadraticStock64MiddleBudget99

/-! Reduce the remaining charge to the archived prefix, allowing grouped rounding. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

def archivedPrefixAllowance (i : Fin 99) : ℕ :=
  fusedHeadCap i+14000-groupedMiddleCap i-prefixSeam (prefixFee i 5632) (middleFee i 5633)

private theorem prefixAllowanceFits :
    ∀ i : Fin 99, groupedMiddleCap i+prefixSeam (prefixFee i 5632) (middleFee i 5633) ≤
      fusedHeadCap i+14000 := by decide +kernel

private theorem middlePrice_agrees (i : Fin 99) {k : ℕ} (start : 5633 ≤ k) :
    feesWith middleFee i k = middlePrice i k := by
  simp only [feesWith, middlePrice, ite_eq_right (Nat.not_lt.mpr start)]

theorem head_budget_of_archived_prefix_charge (i : Fin 99)
    (oldHead : prefixSubtotal i ≤ archivedPrefixAllowance i) :
    headCharge (feesWith middleFee i) ≤ fusedHeadCap i+14000 := by
  have agree (k : ℕ) (_ : 1600 ≤ k) (early : k < 5633) :
      feesWith middleFee i k = prefixFee i k := ite_eq_left early
  have seam : feesWith middleFee i 5633 = middleFee i 5633 := rfl
  have middle : middleHeadCharge (feesWith middleFee i) = middleHeadCharge (middlePrice i) := by
    unfold middleHeadCharge
    apply sum_congr rfl
    intro j _
    rw [middlePrice_agrees i (by omega : 5633 ≤ 5633+j),
        middlePrice_agrees i (by omega : 5633 ≤ 5634+j)]
  rw [headCharge_split i agree, seam, middle]
  have main := grouped_middle_budget i
  have fits := prefixAllowanceFits i
  unfold archivedPrefixAllowance at oldHead
  omega

theorem target_of_archived_prefix_charge
    (oldHead : ∀ i, prefixSubtotal i ≤ archivedPrefixAllowance i) : Target := by
  refine target_of_stock_bands (headCap:=fun i => fusedHeadCap i+14000)
    (fun i => head_budget_of_archived_prefix_charge i (oldHead i)) ?_ middle_quotes
    (tail_quotes_of_prefix_and_hard stock64_prefixStageAnchor stockTailHardReadoutsPlateau)
  intro i
  have reserve := fusedReserve i
  dsimp only at reserve ⊢
  omega

#print axioms target_of_archived_prefix_charge

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
