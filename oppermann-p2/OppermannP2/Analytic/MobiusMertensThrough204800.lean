import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough188416

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 188417 16384 = true :=
  mertensPrefix% prime, values, factor, 188417, 16384

attribute [local irreducible] checkPrefix

theorem checked_through204800 : checkPrefix prime values factor 2 204799 = true :=
  @checkPrefix_join prime values factor 2 188415 16384 checked_through188416 part

theorem mertens_through204800 {n : ℕ} (fit : n ≤ 204800) : values n = mertens n :=
  mertens_readout (top:=204800) (fun p within => prime_valid p (within.trans (by decide : 204800 ≤ 262144)))
    values_zero values_one checked_through204800 n fit

#print axioms mertens_through204800

end OppermannP2.MobiusChebyshev.Base18
