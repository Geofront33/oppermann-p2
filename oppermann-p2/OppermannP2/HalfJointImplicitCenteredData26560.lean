import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26560

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26560-head-fees.bin", 1377
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26560-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 37 1857 26040 26188 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139253392348 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35549526243 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5747 price4 0 5747=286352465067 :=
  centeredQuartetReplay% 5747, price4, "data/joint-centered-26560-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22988 price=461155383658 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22988 price=286352465067 :=
    (centeredSuffix_eq_quartets 5747 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26560


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26564

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26564-head-fees.bin", 1378
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26564-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 38 1858 26040 26192 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139255202550 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35550037779 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5748 price4 0 5748=286353683783 :=
  centeredQuartetReplay% 5748, price4, "data/joint-centered-26564-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22992 price=461158924112 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22992 price=286353683783 :=
    (centeredSuffix_eq_quartets 5748 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26564


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26568

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26568-head-fees.bin", 1379
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26568-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 39 1859 26040 26196 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139257012199 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35550549151 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5749 price4 0 5749=286354905525 :=
  centeredQuartetReplay% 5749, price4, "data/joint-centered-26568-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22996 price=461162466875 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22996 price=286354905525 :=
    (centeredSuffix_eq_quartets 5749 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26568


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26572

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26572-head-fees.bin", 1380
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26572-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 40 1860 26040 26200 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139258821301 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35551060364 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5750 price4 0 5750=286356130379 :=
  centeredQuartetReplay% 5750, price4, "data/joint-centered-26572-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23000 price=461166012044 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23000 price=286356130379 :=
    (centeredSuffix_eq_quartets 5750 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26572
