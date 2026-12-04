import OppermannP2.Analytic.MobiusMertensBase
import OppermannP2.Analytic.MobiusMertensThrough253952

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 253953 8192 = true :=
  mertensPrefix% prime, values, factor, 253953, 8192

attribute [local irreducible] checkPrefix

theorem checked_through262144 : checkPrefix prime values factor 2 262143 = true :=
  @checkPrefix_join prime values factor 2 253951 8192 checked_through253952 part

theorem mertens_through262144 {n : ℕ} (fit : n ≤ 262144) : values n = mertens n :=
  mertens_readout (top:=262144) (fun p within => prime_valid p (within.trans (by decide : 262144 ≤ 262144)))
    values_zero values_one checked_through262144 n fit

#print axioms mertens_through262144

end OppermannP2.MobiusChebyshev.Base18
