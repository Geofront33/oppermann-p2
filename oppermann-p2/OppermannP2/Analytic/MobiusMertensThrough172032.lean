import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough155648

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 155649 16384 = true :=
  mertensPrefix% prime, values, factor, 155649, 16384

attribute [local irreducible] checkPrefix

theorem checked_through172032 : checkPrefix prime values factor 2 172031 = true :=
  @checkPrefix_join prime values factor 2 155647 16384 checked_through155648 part

theorem mertens_through172032 {n : ℕ} (fit : n ≤ 172032) : values n = mertens n :=
  mertens_readout (top:=172032) (fun p within => prime_valid p (within.trans (by decide : 172032 ≤ 262144)))
    values_zero values_one checked_through172032 n fit

#print axioms mertens_through172032

end OppermannP2.MobiusChebyshev.Base18
