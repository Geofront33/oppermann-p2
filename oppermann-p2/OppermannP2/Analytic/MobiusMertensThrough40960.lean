import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough24576

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 24577 16384 = true :=
  mertensPrefix% prime, values, factor, 24577, 16384

attribute [local irreducible] checkPrefix

theorem checked_through40960 : checkPrefix prime values factor 2 40959 = true :=
  @checkPrefix_join prime values factor 2 24575 16384 checked_through24576 part

theorem mertens_through40960 {n : ℕ} (fit : n ≤ 40960) : values n = mertens n :=
  mertens_readout (top:=40960) (fun p within => prime_valid p (within.trans (by decide : 40960 ≤ 262144)))
    values_zero values_one checked_through40960 n fit

#print axioms mertens_through40960

end OppermannP2.MobiusChebyshev.Base18
