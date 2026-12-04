import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough57344

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 57345 16384 = true :=
  mertensPrefix% prime, values, factor, 57345, 16384

attribute [local irreducible] checkPrefix

theorem checked_through73728 : checkPrefix prime values factor 2 73727 = true :=
  @checkPrefix_join prime values factor 2 57343 16384 checked_through57344 part

theorem mertens_through73728 {n : ℕ} (fit : n ≤ 73728) : values n = mertens n :=
  mertens_readout (top:=73728) (fun p within => prime_valid p (within.trans (by decide : 73728 ≤ 262144)))
    values_zero values_one checked_through73728 n fit

#print axioms mertens_through73728

end OppermannP2.MobiusChebyshev.Base18
