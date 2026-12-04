import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough172032

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 172033 16384 = true :=
  mertensPrefix% prime, values, factor, 172033, 16384

attribute [local irreducible] checkPrefix

theorem checked_through188416 : checkPrefix prime values factor 2 188415 = true :=
  @checkPrefix_join prime values factor 2 172031 16384 checked_through172032 part

theorem mertens_through188416 {n : ℕ} (fit : n ≤ 188416) : values n = mertens n :=
  mertens_readout (top:=188416) (fun p within => prime_valid p (within.trans (by decide : 188416 ≤ 262144)))
    values_zero values_one checked_through188416 n fit

#print axioms mertens_through188416

end OppermannP2.MobiusChebyshev.Base18
