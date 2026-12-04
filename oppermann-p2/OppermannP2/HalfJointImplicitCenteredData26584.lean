import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26584

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26584-head-fees.bin", 1383
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26584-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 43 1863 26040 26212 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139264245278 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35552593083 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5753 price4 0 5753=286359799326 :=
  centeredQuartetReplay% 5753, price4, "data/joint-centered-26584-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23012 price=461176637687 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23012 price=286359799326 :=
    (centeredSuffix_eq_quartets 5753 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26584


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26588

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26588-head-fees.bin", 1384
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26588-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 44 1864 26040 26216 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139266052163 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35553103670 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5754 price4 0 5754=286361008723 :=
  centeredQuartetReplay% 5754, price4, "data/joint-centered-26588-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23016 price=461180164556 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23016 price=286361008723 :=
    (centeredSuffix_eq_quartets 5754 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26588


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26592

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26592-head-fees.bin", 1385
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26592-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 45 1865 26040 26220 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139267858504 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35553614110 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5755 price4 0 5755=286362221012 :=
  centeredQuartetReplay% 5755, price4, "data/joint-centered-26592-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23020 price=461183693626 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23020 price=286362221012 :=
    (centeredSuffix_eq_quartets 5755 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26592


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26596

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26596-head-fees.bin", 1386
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26596-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 46 1866 26040 26224 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139269664288 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35554124390 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5756 price4 0 5756=286363436507 :=
  centeredQuartetReplay% 5756, price4, "data/joint-centered-26596-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 23024 price=461187225185 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 23024 price=286363436507 :=
    (centeredSuffix_eq_quartets 5756 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26596
