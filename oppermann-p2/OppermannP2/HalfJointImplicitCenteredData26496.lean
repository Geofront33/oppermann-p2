import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26496

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26496-head-fees.bin", 1361
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26496-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 21 1841 26040 26124 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139224353708 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35541320484 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5731 price4 0 5731=286332873927 :=
  centeredQuartetReplay% 5731, price4, "data/joint-centered-26496-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22924 price=461098548119 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22924 price=286332873927 :=
    (centeredSuffix_eq_quartets 5731 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26496


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26500

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26500-head-fees.bin", 1362
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26500-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 22 1842 26040 26128 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139226172796 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35541834523 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5732 price4 0 5732=286334099337 :=
  centeredQuartetReplay% 5732, price4, "data/joint-centered-26500-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22928 price=461102106656 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22928 price=286334099337 :=
    (centeredSuffix_eq_quartets 5732 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26500


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26504

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26504-head-fees.bin", 1363
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26504-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 23 1843 26040 26132 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139227991310 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35542348404 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5733 price4 0 5733=286335327607 :=
  centeredQuartetReplay% 5733, price4, "data/joint-centered-26504-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22932 price=461105667321 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22932 price=286335327607 :=
    (centeredSuffix_eq_quartets 5733 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26504


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26508

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26508-head-fees.bin", 1364
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26508-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 24 1844 26040 26136 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139229809288 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35542862123 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5734 price4 0 5734=286336559193 :=
  centeredQuartetReplay% 5734, price4, "data/joint-centered-26508-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22936 price=461109230604 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22936 price=286336559193 :=
    (centeredSuffix_eq_quartets 5734 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26508
