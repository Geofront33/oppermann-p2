import OppermannP2.Analytic.MobiusMertensBase

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor 2 8191 = true :=
  mertensPrefix% prime, values, factor, 2, 8191

theorem checked_through8192 : checkPrefix prime values factor 2 8191 = true :=
  part

theorem mertens_through8192 {n : ℕ} (fit : n ≤ 8192) : values n = mertens n :=
  mertens_readout (fun p within => prime_valid p (within.trans (by decide : 8192 ≤ 262144)))
    values_zero values_one checked_through8192 n fit

#print axioms mertens_through8192

end OppermannP2.MobiusChebyshev.Base18
