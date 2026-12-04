import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26432

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26432-head-fees.bin", 1345
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26432-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 5 1825 26040 26060 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139195172432 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35533074430 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5715 price4 0 5715=286313176761 :=
  centeredQuartetReplay% 5715, price4, "data/joint-centered-26432-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22860 price=461041423623 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22860 price=286313176761 :=
    (centeredSuffix_eq_quartets 5715 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26432


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26436

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26436-head-fees.bin", 1346
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26436-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 6 1826 26040 26064 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139197000465 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35533590989 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5716 price4 0 5716=286314408818 :=
  centeredQuartetReplay% 5716, price4, "data/joint-centered-26436-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22864 price=461045000272 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22864 price=286314408818 :=
    (centeredSuffix_eq_quartets 5716 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26436


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26440

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26440-head-fees.bin", 1347
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26440-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 7 1827 26040 26068 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139198827927 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35534107403 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5717 price4 0 5717=286315643742 :=
  centeredQuartetReplay% 5717, price4, "data/joint-centered-26440-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22868 price=461048579072 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22868 price=286315643742 :=
    (centeredSuffix_eq_quartets 5717 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26440


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26444

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26444-head-fees.bin", 1348
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26444-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 8 1828 26040 26072 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139200654859 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35534623646 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5718 price4 0 5718=286316881923 :=
  centeredQuartetReplay% 5718, price4, "data/joint-centered-26444-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22872 price=461052160428 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22872 price=286316881923 :=
    (centeredSuffix_eq_quartets 5718 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26444
