import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26528

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26528-head-fees.bin", 1369
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26528-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 29 1849 26040 26156 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139238890786 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35545428380 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5739 price4 0 5739=286342682757 :=
  centeredQuartetReplay% 5739, price4, "data/joint-centered-26528-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22956 price=461127001923 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22956 price=286342682757 :=
    (centeredSuffix_eq_quartets 5739 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26528


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26532

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26532-head-fees.bin", 1370
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26532-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 30 1850 26040 26160 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139240705415 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35545941161 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5740 price4 0 5740=286343904809 :=
  centeredQuartetReplay% 5740, price4, "data/joint-centered-26532-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22960 price=461130551385 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22960 price=286343904809 :=
    (centeredSuffix_eq_quartets 5740 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26532


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26536

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26536-head-fees.bin", 1371
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26536-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 31 1851 26040 26164 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139242519491 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35546453784 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5741 price4 0 5741=286345129769 :=
  centeredQuartetReplay% 5741, price4, "data/joint-centered-26536-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22964 price=461134103044 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22964 price=286345129769 :=
    (centeredSuffix_eq_quartets 5741 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26536


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26540

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26540-head-fees.bin", 1372
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26540-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 32 1852 26040 26168 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139244333042 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35546966252 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5742 price4 0 5742=286346357967 :=
  centeredQuartetReplay% 5742, price4, "data/joint-centered-26540-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22968 price=461137657261 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22968 price=286346357967 :=
    (centeredSuffix_eq_quartets 5742 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26540
