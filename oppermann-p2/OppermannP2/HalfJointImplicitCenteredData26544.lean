import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26544

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26544-head-fees.bin", 1373
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26544-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 33 1853 26040 26172 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139246146011 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35547478562 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5743 price4 0 5743=286347589103 :=
  centeredQuartetReplay% 5743, price4, "data/joint-centered-26544-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22972 price=461141213676 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22972 price=286347589103 :=
    (centeredSuffix_eq_quartets 5743 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26544


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26548

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26548-head-fees.bin", 1374
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26548-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 34 1854 26040 26176 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139247958427 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35547990718 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5744 price4 0 5744=286348823374 :=
  centeredQuartetReplay% 5744, price4, "data/joint-centered-26548-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22976 price=461144772519 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22976 price=286348823374 :=
    (centeredSuffix_eq_quartets 5744 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26548


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26552

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26552-head-fees.bin", 1375
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26552-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 35 1855 26040 26180 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139249770273 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35548502716 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5745 price4 0 5745=286350036822 :=
  centeredQuartetReplay% 5745, price4, "data/joint-centered-26552-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22980 price=461148309811 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22980 price=286350036822 :=
    (centeredSuffix_eq_quartets 5745 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26552


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26556

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26556-head-fees.bin", 1376
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26556-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 36 1856 26040 26184 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139251581609 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35549014565 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5746 price4 0 5746=286351249573 :=
  centeredQuartetReplay% 5746, price4, "data/joint-centered-26556-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22984 price=461151845747 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22984 price=286351249573 :=
    (centeredSuffix_eq_quartets 5746 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26556
