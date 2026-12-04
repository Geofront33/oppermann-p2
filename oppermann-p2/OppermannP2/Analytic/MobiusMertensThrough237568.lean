import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough221184

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 221185 16384 = true :=
  mertensPrefix% prime, values, factor, 221185, 16384

attribute [local irreducible] checkPrefix

theorem checked_through237568 : checkPrefix prime values factor 2 237567 = true :=
  @checkPrefix_join prime values factor 2 221183 16384 checked_through221184 part

theorem mertens_through237568 {n : ℕ} (fit : n ≤ 237568) : values n = mertens n :=
  mertens_readout (top:=237568) (fun p within => prime_valid p (within.trans (by decide : 237568 ≤ 262144)))
    values_zero values_one checked_through237568 n fit

#print axioms mertens_through237568

end OppermannP2.MobiusChebyshev.Base18
