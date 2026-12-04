import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.PackedPowers
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.FastPowers

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

abbrev fastPackedPower := AdaptiveD9CompactBand2000Through2008.fastPackedPower

theorem fastPackedPower_eq (m : ℤ) : fastPackedPower m=packedPower m :=
  AdaptiveD9CompactBand2000Through2008.fastPackedPower_eq m

#print axioms fastPackedPower_eq

end OppermannP2.AdaptiveD9CompactBand2096Through2110
