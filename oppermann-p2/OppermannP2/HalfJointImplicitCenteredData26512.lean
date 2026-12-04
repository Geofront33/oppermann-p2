import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26512

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26512-head-fees.bin", 1365
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26512-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 25 1845 26040 26140 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139231626697 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35543375687 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5735 price4 0 5735=286337793564 :=
  centeredQuartetReplay% 5735, price4, "data/joint-centered-26512-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22940 price=461112795948 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22940 price=286337793564 :=
    (centeredSuffix_eq_quartets 5735 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26512


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26516

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26516-head-fees.bin", 1366
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26516-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 26 1846 26040 26144 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139233443556 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35543889097 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5736 price4 0 5736=286339031259 :=
  centeredQuartetReplay% 5736, price4, "data/joint-centered-26516-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22944 price=461116363912 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22944 price=286339031259 :=
    (centeredSuffix_eq_quartets 5736 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26516


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26520

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26520-head-fees.bin", 1367
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26520-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 27 1847 26040 26148 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139235259872 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35544402355 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5737 price4 0 5737=286340247864 :=
  centeredQuartetReplay% 5737, price4, "data/joint-centered-26520-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22948 price=461119910091 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22948 price=286340247864 :=
    (centeredSuffix_eq_quartets 5737 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26520


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26524

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26524-head-fees.bin", 1368
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26524-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 28 1848 26040 26152 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139237075613 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35544915445 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5738 price4 0 5738=286341463954 :=
  centeredQuartetReplay% 5738, price4, "data/joint-centered-26524-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22952 price=461123455012 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22952 price=286341463954 :=
    (centeredSuffix_eq_quartets 5738 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26524
