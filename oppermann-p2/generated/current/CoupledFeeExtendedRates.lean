import CoupledFeeReceipt
import Lean

/-! Continue the exact centered fees through the 234th packet. -/

namespace OppermannP2.CoupledFee

open Lean Meta Elab Term
open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic
open HalfTerminalQuadratic.CommonScaleFee (reciprocalTicks)
open HalfTerminalQuadratic.SharpPacket
open private up_eq_one from SharpCenteredFee

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option exponentiation.threshold 1500000

private def proposeReciprocal (index : ℕ) : ℕ :=
  (List.range 128).foldl (fun word j =>
    word + (reciprocalTicks (3200+128*index+j) <<< (SimdWords.width*(127-j)))) 0

elab "coupledRatesTail%" : term => do
  let words := (List.range' 217 17).map fun i => mkRawNatLit (proposeReciprocal i)
  mkArrayLit (Lean.mkConst ``Nat) words

private def tailReciprocals : Array ℕ := coupledRatesTail%

private def tailReciprocal (i : ℕ) : ℕ := tailReciprocals[i-217]?.getD 0

private def checkReciprocal (i : ℕ) : Bool :=
  (List.range 128).all fun j =>
    digit (tailReciprocal i) (127-j) == reciprocalTicks (3200+128*i+j)

private theorem reciprocalChecked : (List.range' 217 17).all checkReciprocal=true :=
  seedFeeCheck% "17 additional reciprocal rate packets"

private theorem tailReciprocal_at {i j : ℕ}
    (old : 217 ≤ i) (fits : i < 234) (lane : j < 128) :
    digit (tailReciprocal i) (127-j)=reciprocalTicks (3200+128*i+j) := by
  have packet := List.all_eq_true.mp reciprocalChecked i (List.mem_range'_1.mpr ⟨old, fits⟩)
  exact beq_iff_eq.mp (List.all_eq_true.mp packet j (List.mem_range.mpr lane))

private theorem upperTickOne {k : ℕ} (late : 30977 ≤ k) (fits : k ≤ 33152) :
    sharperUpperTicks k=1 := by
  have large : ¬k<3584 := by omega
  let a := 4*69315*k*centeredPrecision
  let b := fun i : ℕ => 1280000000*2^i
  have apos : 0<a := by dsimp [a, centeredPrecision]; omega
  have bound : a≤b (k/256) := calc
    a ≤ 4*69315*33152*centeredPrecision := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fits)
    _ ≤ b 80 := by decide
    _ ≤ b (k/256) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [sharperUpperTicks, centeredUpperTicks, ite_eq_right large]
  change min (min 66000000 (21100000+up a (b (k/256)))) (up a (b (k/256)))=1
  rw [up_eq_one apos bound]
  decide

private def principalWord (i : ℕ) : ℕ :=
  if i<217 then RateBank.principalWord i else tailReciprocal i

private def fallWord (i : ℕ) : ℕ :=
  if i<217 then RateBank.fallWord i else splat 128 22727274

private theorem principalAt {i j : ℕ} (fits : i < 234) (lane : j < 128) :
    digit (principalWord i) (127-j)=reciprocalTicks (3200+128*i+j) := by
  by_cases old : i<217
  · rw [principalWord, ite_eq_left old]
    exact RateBank.recipAt old lane
  · rw [principalWord, ite_eq_right old]
    exact tailReciprocal_at (by omega) fits lane

private theorem fallAt {i j : ℕ} (fits : i < 234) (lane : j < 128) :
    digit (fallWord i) (127-j)=fallTicks (3200+128*i) (3200+128*i+j) := by
  by_cases old : i<217
  · rw [fallWord, ite_eq_left old]
    exact RateBank.fallAt old lane
  · rw [fallWord, ite_eq_right old, digit_splat _ _ _ (by decide), ite_eq_left (by omega)]
    rw [fallTicks, upperTickOne (by omega) (by omega), riseTicks, riseDivisor, ite_eq_right (by omega)]
    decide

/-- The original coefficients plus the shared exact continuation. -/
def extendedRates : FeeRates := ⟨234, principalWord, fallWord, principalAt, fallAt⟩

#print axioms reciprocalChecked
#print axioms extendedRates

end OppermannP2.CoupledFee
