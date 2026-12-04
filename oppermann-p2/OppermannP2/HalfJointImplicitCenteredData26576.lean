import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26576

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26576-head-fees.bin", 1381
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26576-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 41 1861 26040 26204 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139260629847 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35551571423 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5751 price4 0 5751=286357358115 :=
  centeredQuartetReplay% 5751, price4, "data/joint-centered-26576-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23004 price=461169559385 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23004 price=286357358115 :=
    (centeredSuffix_eq_quartets 5751 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26576


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26580

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26580-head-fees.bin", 1382
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26580-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 42 1862 26040 26208 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139262437841 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35552082334 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5752 price4 0 5752=286358589194 :=
  centeredQuartetReplay% 5752, price4, "data/joint-centered-26580-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23008 price=461173109369 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23008 price=286358589194 :=
    (centeredSuffix_eq_quartets 5752 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26580
