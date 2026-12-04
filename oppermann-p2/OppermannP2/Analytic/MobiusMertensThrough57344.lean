import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough40960

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 40961 16384 = true :=
  mertensPrefix% prime, values, factor, 40961, 16384

attribute [local irreducible] checkPrefix

theorem checked_through57344 : checkPrefix prime values factor 2 57343 = true :=
  @checkPrefix_join prime values factor 2 40959 16384 checked_through40960 part

theorem mertens_through57344 {n : ℕ} (fit : n ≤ 57344) : values n = mertens n :=
  mertens_readout (top:=57344) (fun p within => prime_valid p (within.trans (by decide : 57344 ≤ 262144)))
    values_zero values_one checked_through57344 n fit

#print axioms mertens_through57344

end OppermannP2.MobiusChebyshev.Base18
