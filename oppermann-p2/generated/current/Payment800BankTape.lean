import SharedWordReader
import OppermannP2.HalfTerminalQuadraticBankFees
import OppermannP2.Analytic.FourierRadixCertificate

/-! Compact readout of the verified reciprocal masses, shared by all heads. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open FourierRadixCertificate LegendreP2.FiniteSieve
open LegendreP2.Joint.PrimeSegments (recorded)

def lowMassWord : ℕ := sharedWord% "low-rates.bin"
def middleMassWord : ℕ := sharedWord% "middle-rates.bin"
def lowRate (j : ℕ) : ℕ := readDigit lowMassWord 64 j
def middleRate (j : ℕ) : ℕ := readDigit middleMassWord 64 j

def lowSelected (bin : ReciprocalBin) : Bool :=
  decide (1792 ≤ bin.score ∧ bin.score < 2816)

def lowPairs : List (ℕ×ℕ) :=
  (SimdReciprocal.allBins.filter lowSelected).map (fun bin => (bin.score,bin.mass))

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem lowRatesMatch : lowPairs = (List.range 1024).map (fun j => (1792+j,lowRate j)) := by
  decide +kernel

theorem middleRatesMatch :
    (List.range 96).map (fun j => (recorded j).upper) = (List.range 96).map middleRate := by
  decide +kernel

#print axioms lowRatesMatch
#print axioms middleRatesMatch

end OppermannP2.FiniteFeeChord.Zero800.Fixed
