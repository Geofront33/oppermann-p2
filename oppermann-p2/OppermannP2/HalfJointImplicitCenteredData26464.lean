import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26464

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26464-head-fees.bin", 1353
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26464-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 13 1833 26040 26092 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139209780968 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35537202510 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5723 price4 0 5723=286323038720 :=
  centeredQuartetReplay% 5723, price4, "data/joint-centered-26464-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22892 price=461070022198 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22892 price=286323038720 :=
    (centeredSuffix_eq_quartets 5723 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26464


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26468

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26468-head-fees.bin", 1354
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26468-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 14 1834 26040 26096 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139211604525 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35537717806 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5724 price4 0 5724=286324267411 :=
  centeredQuartetReplay% 5724, price4, "data/joint-centered-26468-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22896 price=461073589742 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22896 price=286324267411 :=
    (centeredSuffix_eq_quartets 5724 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26468


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26472

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26472-head-fees.bin", 1355
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26472-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 15 1835 26040 26100 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139213427492 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35538232950 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5725 price4 0 5725=286325499017 :=
  centeredQuartetReplay% 5725, price4, "data/joint-centered-26472-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22900 price=461077159459 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22900 price=286325499017 :=
    (centeredSuffix_eq_quartets 5725 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26472


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26476

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26476-head-fees.bin", 1356
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26476-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 16 1836 26040 26104 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139215249926 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35538747926 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5726 price4 0 5726=286326733882 :=
  centeredQuartetReplay% 5726, price4, "data/joint-centered-26476-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22904 price=461080731734 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22904 price=286326733882 :=
    (centeredSuffix_eq_quartets 5726 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26476
