module

public import LegendreP2.SimdBankData

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdReciprocal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

/-- The complete reciprocal-bin witness, checked against all 4,194,304
positions of the proven prime bitmap. -/
theorem allBins_checked : fromBits 22 0 (slice 0 22) = allBins :=
  bankProof% audited [0,22]

end LegendreP2.FiniteSieve.SimdReciprocal
