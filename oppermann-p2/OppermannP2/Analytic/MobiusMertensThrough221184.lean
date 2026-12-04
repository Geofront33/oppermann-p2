import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough204800

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 204801 16384 = true :=
  mertensPrefix% prime, values, factor, 204801, 16384

attribute [local irreducible] checkPrefix

theorem checked_through221184 : checkPrefix prime values factor 2 221183 = true :=
  @checkPrefix_join prime values factor 2 204799 16384 checked_through204800 part

theorem mertens_through221184 {n : ℕ} (fit : n ≤ 221184) : values n = mertens n :=
  mertens_readout (top:=221184) (fun p within => prime_valid p (within.trans (by decide : 221184 ≤ 262144)))
    values_zero values_one checked_through221184 n fit

#print axioms mertens_through221184

end OppermannP2.MobiusChebyshev.Base18
