import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough237568

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 237569 16384 = true :=
  mertensPrefix% prime, values, factor, 237569, 16384

attribute [local irreducible] checkPrefix

theorem checked_through253952 : checkPrefix prime values factor 2 253951 = true :=
  @checkPrefix_join prime values factor 2 237567 16384 checked_through237568 part

theorem mertens_through253952 {n : ℕ} (fit : n ≤ 253952) : values n = mertens n :=
  mertens_readout (top:=253952) (fun p within => prime_valid p (within.trans (by decide : 253952 ≤ 262144)))
    values_zero values_one checked_through253952 n fit

#print axioms mertens_through253952

end OppermannP2.MobiusChebyshev.Base18
