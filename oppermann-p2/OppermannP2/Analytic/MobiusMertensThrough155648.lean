import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough139264

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 139265 16384 = true :=
  mertensPrefix% prime, values, factor, 139265, 16384

attribute [local irreducible] checkPrefix

theorem checked_through155648 : checkPrefix prime values factor 2 155647 = true :=
  @checkPrefix_join prime values factor 2 139263 16384 checked_through139264 part

theorem mertens_through155648 {n : ℕ} (fit : n ≤ 155648) : values n = mertens n :=
  mertens_readout (top:=155648) (fun p within => prime_valid p (within.trans (by decide : 155648 ≤ 262144)))
    values_zero values_one checked_through155648 n fit

#print axioms mertens_through155648

end OppermannP2.MobiusChebyshev.Base18
