import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough122880

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 122881 16384 = true :=
  mertensPrefix% prime, values, factor, 122881, 16384

attribute [local irreducible] checkPrefix

theorem checked_through139264 : checkPrefix prime values factor 2 139263 = true :=
  @checkPrefix_join prime values factor 2 122879 16384 checked_through122880 part

theorem mertens_through139264 {n : ℕ} (fit : n ≤ 139264) : values n = mertens n :=
  mertens_readout (top:=139264) (fun p within => prime_valid p (within.trans (by decide : 139264 ≤ 262144)))
    values_zero values_one checked_through139264 n fit

#print axioms mertens_through139264

end OppermannP2.MobiusChebyshev.Base18
