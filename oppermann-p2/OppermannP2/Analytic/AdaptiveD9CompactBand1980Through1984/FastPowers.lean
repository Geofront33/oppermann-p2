import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PackedPowers
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.FastPowers

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

abbrev fastPackedPower := AdaptiveD9CompactBand2000Through2008.fastPackedPower

theorem fastPackedPower_eq (m : ℤ) : fastPackedPower m=packedPower m :=
  AdaptiveD9CompactBand2000Through2008.fastPackedPower_eq m

#print axioms fastPackedPower_eq

end OppermannP2.AdaptiveD9CompactBand1980Through1984
