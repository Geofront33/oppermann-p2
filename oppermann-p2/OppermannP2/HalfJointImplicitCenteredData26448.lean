import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26448

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26448-head-fees.bin", 1349
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26448-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 9 1829 26040 26076 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139202481186 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35535139742 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5719 price4 0 5719=286318122960 :=
  centeredQuartetReplay% 5719, price4, "data/joint-centered-26448-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22876 price=461055743888 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22876 price=286318122960 :=
    (centeredSuffix_eq_quartets 5719 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26448


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26452

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26452-head-fees.bin", 1350
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26452-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 10 1830 26040 26080 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139204306970 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35535655668 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5720 price4 0 5720=286319367439 :=
  centeredQuartetReplay% 5720, price4, "data/joint-centered-26452-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22880 price=461059330077 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22880 price=286319367439 :=
    (centeredSuffix_eq_quartets 5720 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26452


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26456

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26456-head-fees.bin", 1351
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26456-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 11 1831 26040 26084 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139206132211 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35536171438 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5721 price4 0 5721=286320590636 :=
  centeredQuartetReplay% 5721, price4, "data/joint-centered-26456-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22884 price=461062894285 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22884 price=286320590636 :=
    (centeredSuffix_eq_quartets 5721 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26456


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26460

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26460-head-fees.bin", 1352
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26460-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 12 1832 26040 26088 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139207956870 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35536687052 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5722 price4 0 5722=286321813271 :=
  centeredQuartetReplay% 5722, price4, "data/joint-centered-26460-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22888 price=461066457193 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22888 price=286321813271 :=
    (centeredSuffix_eq_quartets 5722 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26460
