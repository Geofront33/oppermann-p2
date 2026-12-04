import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough90112

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 90113 16384 = true :=
  mertensPrefix% prime, values, factor, 90113, 16384

attribute [local irreducible] checkPrefix

theorem checked_through106496 : checkPrefix prime values factor 2 106495 = true :=
  @checkPrefix_join prime values factor 2 90111 16384 checked_through90112 part

theorem mertens_through106496 {n : ℕ} (fit : n ≤ 106496) : values n = mertens n :=
  mertens_readout (top:=106496) (fun p within => prime_valid p (within.trans (by decide : 106496 ≤ 262144)))
    values_zero values_one checked_through106496 n fit

#print axioms mertens_through106496

end OppermannP2.MobiusChebyshev.Base18
