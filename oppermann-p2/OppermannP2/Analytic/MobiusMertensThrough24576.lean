import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough8192

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 8193 16384 = true :=
  mertensPrefix% prime, values, factor, 8193, 16384

attribute [local irreducible] checkPrefix

theorem checked_through24576 : checkPrefix prime values factor 2 24575 = true :=
  @checkPrefix_join prime values factor 2 8191 16384 checked_through8192 part

theorem mertens_through24576 {n : ℕ} (fit : n ≤ 24576) : values n = mertens n :=
  mertens_readout (top:=24576) (fun p within => prime_valid p (within.trans (by decide : 24576 ≤ 262144)))
    values_zero values_one checked_through24576 n fit

#print axioms mertens_through24576

end OppermannP2.MobiusChebyshev.Base18
