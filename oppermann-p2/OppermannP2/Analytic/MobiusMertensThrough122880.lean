import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough106496

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 106497 16384 = true :=
  mertensPrefix% prime, values, factor, 106497, 16384

attribute [local irreducible] checkPrefix

theorem checked_through122880 : checkPrefix prime values factor 2 122879 = true :=
  @checkPrefix_join prime values factor 2 106495 16384 checked_through106496 part

theorem mertens_through122880 {n : ℕ} (fit : n ≤ 122880) : values n = mertens n :=
  mertens_readout (top:=122880) (fun p within => prime_valid p (within.trans (by decide : 122880 ≤ 262144)))
    values_zero values_one checked_through122880 n fit

#print axioms mertens_through122880

end OppermannP2.MobiusChebyshev.Base18
