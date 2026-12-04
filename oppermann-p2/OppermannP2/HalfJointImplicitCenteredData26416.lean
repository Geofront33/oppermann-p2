import OppermannP2.HalfJointImplicitCenteredArithmetic
import OppermannP2.HalfJointImplicitCenteredReference
import OppermannP2.HalfJointImplicitCenteredSharedTail
import OppermannP2.HalfTerminalBankReplay

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26416

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26416-head-fees.bin", 1341
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26416-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 1 1821 26040 26044 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139187854733 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35531006587 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5711 price4 0 5711=286308247733 :=
  centeredQuartetReplay% 5711, price4, "data/joint-centered-26416-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22844 price=461027109053 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22844 price=286308247733 :=
    (centeredSuffix_eq_quartets 5711 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26416


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26420

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26420-head-fees.bin", 1342
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26420-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 2 1822 26040 26048 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139189684989 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35531523789 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5712 price4 0 5712=286309495485 :=
  centeredQuartetReplay% 5712, price4, "data/joint-centered-26420-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22848 price=461030704263 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22848 price=286309495485 :=
    (centeredSuffix_eq_quartets 5712 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26420


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26424

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26424-head-fees.bin", 1343
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26424-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 3 1823 26040 26052 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139191514701 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35532040827 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5713 price4 0 5713=286310722107 :=
  centeredQuartetReplay% 5713, price4, "data/joint-centered-26424-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22852 price=461034277635 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22852 price=286310722107 :=
    (centeredSuffix_eq_quartets 5713 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26424


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26428

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open HalfTerminalQuadratic (lowWord lowWord_eq_bank middleWord centeredSuffix centeredQuartetPart
  centeredSuffix_eq_quartets)

def headWords : BuchstabRead.Words := refinedFeeQuotes% "joint-centered-26428-head-fees.bin", 1344
def headPick : ℕ → ℕ := refinedPicks% "joint-centered-26428-head-stages.bin"
def headFee (j : ℕ) : ℕ := headWords.cell (j-480)
def price4 : ℕ → ℕ := sharedFee 4 1824 26040 26056 headFee CenteredReference.price
def price (k : ℕ) : ℕ := price4 (k/4)

private theorem low_checked : lowWord (fun k => if k<1920 then 0 else price k)=139193343849 := by
  rw [lowWord_eq_bank]
  decide +kernel

private theorem middle_checked : middleWord price=35532557708 := by decide +kernel

private theorem high_checked : centeredQuartetPart 5714 price4 0 5714=286311948029 :=
  centeredQuartetReplay% 5714, price4, "data/joint-centered-26428-shared-chunks.txt"

theorem debit : lowWord (fun k => if k<1920 then 0 else price k)+middleWord price+
    centeredSuffix 22856 price=461037849586 := by
  rw [low_checked,middle_checked]
  have high : centeredSuffix 22856 price=286311948029 :=
    (centeredSuffix_eq_quartets 5714 price4).trans high_checked
  rw [high]

#print axioms debit

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26428
