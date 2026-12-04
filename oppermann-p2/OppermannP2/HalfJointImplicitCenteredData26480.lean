import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26480

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26480-head-fees.bin", 1357
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26480-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 17 1837 26040 26108 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139217071810 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35539262757 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5727 price4 0 5727=286327971543 :=
  centeredQuartetReplay% 5727, price4, "data/joint-centered-26480-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22908 price=461084306110 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22908 price=286327971543 :=
    (centeredSuffix_eq_quartets 5727 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26480


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26484

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26484-head-fees.bin", 1358
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26484-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 18 1838 26040 26112 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139218893113 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35539777426 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5728 price4 0 5728=286329212589 :=
  centeredQuartetReplay% 5728, price4, "data/joint-centered-26484-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22912 price=461087883128 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22912 price=286329212589 :=
    (centeredSuffix_eq_quartets 5728 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26484


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26488

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26488-head-fees.bin", 1359
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26488-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 19 1839 26040 26116 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139220713877 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35540291940 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5729 price4 0 5729=286330432568 :=
  centeredQuartetReplay% 5729, price4, "data/joint-centered-26488-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22916 price=461091438385 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22916 price=286330432568 :=
    (centeredSuffix_eq_quartets 5729 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26488


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26492

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26492-head-fees.bin", 1360
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26492-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 20 1840 26040 26120 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139222534072 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35540806290 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5730 price4 0 5730=286331651902 :=
  centeredQuartetReplay% 5730, price4, "data/joint-centered-26492-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22920 price=461094992264 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22920 price=286331651902 :=
    (centeredSuffix_eq_quartets 5730 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26492
