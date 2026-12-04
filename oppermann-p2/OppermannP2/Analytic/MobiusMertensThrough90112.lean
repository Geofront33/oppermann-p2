import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough73728

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 73729 16384 = true :=
  mertensPrefix% prime, values, factor, 73729, 16384

attribute [local irreducible] checkPrefix

theorem checked_through90112 : checkPrefix prime values factor 2 90111 = true :=
  @checkPrefix_join prime values factor 2 73727 16384 checked_through73728 part

theorem mertens_through90112 {n : ℕ} (fit : n ≤ 90112) : values n = mertens n :=
  mertens_readout (top:=90112) (fun p within => prime_valid p (within.trans (by decide : 90112 ≤ 262144)))
    values_zero values_one checked_through90112 n fit

#print axioms mertens_through90112

end OppermannP2.MobiusChebyshev.Base18
