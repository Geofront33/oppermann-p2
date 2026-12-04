import OppermannP2.Analytic.CompactThetaCertificate.Complete
import OppermannP2.Analytic.TailPrimeInputsRH

/-! The small exact Chebyshev table, the compact prime counts and
Schoenfeld's estimate give the quartic estimate for all real arguments. -/

namespace OppermannP2.CompactThetaCount

theorem theta4 : LegendreP2.DyadicPrimeMass.Theta4 :=
  TailPrimeInputs.theta4_of_rh_and_compact_theta TailPrimeInputsRH.rh
    (fun _ lo hi => quartic_compact lo hi.le)

#print axioms theta4

end OppermannP2.CompactThetaCount
