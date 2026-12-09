import SharedFeeCorrelation
import SharedWordReader

/-! Run in the output directory of check_shared_zero.py for the
524-to-800 certificate with --fixed-stage --emit-lean-tail. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open FourierRadixCertificate

def tailWord : Nat := sharedWord% "reversed.bin"
def rateWord : Nat := sharedWord% "rates.bin"
def productWord : Nat := sharedWord% "product.bin"
def projected (j : Nat) : Nat := readDigit productWord 128 (35677-32*(551-j))

def principalRate (j : ℕ) : ℕ :=
  let k := 15522+j
  let den := 6*k^3
  (10^12*(6*k*k-3*k+2)+den-1)/den

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem rates_match : rateWord=packBits 128 16 (clippedRates 35678 principalRate) := by decide +kernel

theorem exact_product : tailWord*rateWord=productWord := by decide +kernel

def CurvatureOn (first steps error : ℕ) : Prop :=
  ∀ j, first ≤ j → j+2 ≤ first+steps → -(error:ℤ) ≤
    (projected (j+2):ℤ)-2*(projected (j+1):ℤ)+(projected j:ℤ)

private theorem curvature_sound {first steps error : ℕ}
    (checked : lowerCurvatureCheck steps error (fun j => projected (first+j))=true) :
    CurvatureOn first steps error := by
  intro j low high
  have bound := lowerCurvatureCheck_sound checked (j-first) (by omega)
  have equal : first+(j-first)=j := by omega
  simpa only [←Nat.add_assoc,equal] using bound

theorem curvature :
    CurvatureOn 0 137 (2704751416*10^12) ∧ CurvatureOn 137 138 (2188076042*10^12) ∧
    CurvatureOn 275 138 (1798950900*10^12) ∧ CurvatureOn 413 138 (1507767487*10^12) :=
  ⟨curvature_sound (by decide +kernel),curvature_sound (by decide +kernel),
    curvature_sound (by decide +kernel),curvature_sound (by decide +kernel)⟩

#print axioms rates_match
#print axioms exact_product
#print axioms curvature

end OppermannP2.FiniteFeeChord.Zero800.Fixed
