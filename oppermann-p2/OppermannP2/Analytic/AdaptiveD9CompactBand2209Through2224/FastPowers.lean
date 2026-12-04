import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.PackedPowers
import OppermannP2.Analytic.AdaptiveD9ResiduePower

namespace OppermannP2.AdaptiveD9CompactBand2209Through2224

open BrunBudget

abbrev fastPackedPower := residuePower32

theorem fastPackedPower_eq (m : ℤ) : fastPackedPower m=packedPower m :=
  residuePower32_eq_packed AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

#print axioms fastPackedPower_eq

end OppermannP2.AdaptiveD9CompactBand2209Through2224
