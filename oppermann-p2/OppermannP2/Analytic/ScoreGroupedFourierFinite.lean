import OppermannP2.Analytic.ScoreGroupedFourierArithmetic

/-! Kernel-checked finite Fourier bounds for all four slack bands. The
remaining Fourier tails are analytic bounds and are not in the table. -/

namespace OppermannP2.ScoreGroupedFourierFinite

open ScoreGroupedFourierArithmetic Polynomial

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Bounds in millionths, indexed by the number of ordinary gates, the
truncation flag, and the slack band. -/
def finiteMicros (g : OrdinaryCount) (tv : Bool) (band : Band) : ℕ :=
  if g.val = 0 then
    if tv then ![2169717, 2427858, 2753026, 3127377] band
    else ![1858010, 2116152, 2441320, 2815671] band
  else if g.val = 1 then
    if tv then ![7605822, 8463432, 9543857, 10787749] band
    else ![6163610, 6981562, 8012096, 9198577] band
  else
    if tv then ![27254604, 30159480, 33819324, 38033003] band
    else ![20830412, 23463247, 26780743, 30600428] band

def denominator (g : OrdinaryCount) : ℕ := coefficientScale^(gateCount g) * shiftScale

def checksWindow (g : OrdinaryCount) (tv : Bool) (data : Digits) : Prop :=
  ∀ band : Band,
    2 * data.main * 1000000 ≤ finiteMicros g tv band * denominator g + correction band data * 1000000

def checksGate (g : OrdinaryCount) : Prop :=
  checksWindow g false (scenarioDigits g false) ∧ checksWindow g true (scenarioDigits g true)

private def digitsAt (g : OrdinaryCount) (ordinary precursor : ℕ) : Digits :=
  ⟨FourierRadixCertificate.readDigit (ordinary * precursor) (radixBits g) (targetDigit g),
    fun i => FourierRadixCertificate.readDigit precursor (radixBits g) (targetDigit g-correctionStart-i)⟩

def checksWindowValue (g : OrdinaryCount) (tv : Bool) (ordinary precursor : ℕ) : Bool :=
  forceNat precursor fun precursor =>
    forceNat (digitsAt g ordinary precursor).main fun main =>
      (List.finRange 4).all fun band =>
        let data := ⟨main, (digitsAt g ordinary precursor).correction⟩
        decide (2*main*1000000 ≤ finiteMicros g tv band*denominator g + correction band data*1000000)

private theorem checksWindowValue_iff (g : OrdinaryCount) (tv : Bool) (ordinary precursor : ℕ) :
    checksWindowValue g tv ordinary precursor = true ↔
      checksWindow g tv (digitsAt g ordinary precursor) := by
  unfold checksWindowValue
  simp only [forceNat_eq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h b
    exact h b (by simp)
  · intro h b _
    exact h b

/-- Both window checks reuse the ordinary factor and its power. No band
causes another wide convolution. -/
def checksGateValue (g : OrdinaryCount) : Bool :=
  let bits := radixBits g
  forceNat (FourierRadixCertificate.packBits bits dataHeight ordinaryCoeff) fun ordinary =>
    forceNat (ordinary^g.val) fun power =>
      let weights (tv : Bool) := FourierRadixCertificate.packBits bits (windowHeight g) (windowCoeff g tv)
      checksWindowValue g false ordinary (power*weights false) &&
        checksWindowValue g true ordinary (power*weights true)

private theorem checksGateValue_iff (g : OrdinaryCount) : checksGateValue g = true ↔ checksGate g := by
  simp only [checksGateValue, forceNat_eq, Bool.and_eq_true, checksWindowValue_iff, checksGate,
    scenarioDigits, digitsAt, digits]

private theorem oneGate : checksGateValue 0 = true := by decide +kernel
private theorem twoGates : checksGateValue 1 = true := by decide +kernel
private theorem threeGates : checksGateValue 2 = true := by decide +kernel

private theorem checked (g : OrdinaryCount) : checksGate g :=
  (checksGateValue_iff g).1 (by
    fin_cases g
    · exact oneGate
    · exact twoGates
    · exact threeGates)

/-- The same checked statement supplies each finite grouped convolution
for the analytic Fourier bound. -/
theorem finiteWeightedBound (g : OrdinaryCount) (band : Band) (tv : Bool) :
    (weightedPoly g band tv).coeff (targetDigit g) * 1000000 ≤
      finiteMicros g tv band * denominator g := by
  let data := scenarioDigits g tv
  have mass := weighted_plus_correction g band tv
  change (weightedPoly g band tv).coeff (targetDigit g) + correction band data = 2*data.main at mass
  have budget : 2*data.main*1000000 ≤ finiteMicros g tv band*denominator g + correction band data*1000000 := by
    have pair := checked g
    change checksWindow g false (scenarioDigits g false) ∧ checksWindow g true (scenarioDigits g true) at pair
    cases tv
    · exact pair.1 band
    · exact pair.2 band
  rw [← mass, Nat.add_mul, Nat.add_le_add_iff_right] at budget
  exact budget

theorem firstBandFiniteFull :
    (weightedPoly 2 0 false).coeff (targetDigit 2) * 1000000 ≤ 20830412 * denominator 2 :=
  finiteWeightedBound 2 0 false

#print axioms finiteWeightedBound
#print axioms firstBandFiniteFull

end OppermannP2.ScoreGroupedFourierFinite
