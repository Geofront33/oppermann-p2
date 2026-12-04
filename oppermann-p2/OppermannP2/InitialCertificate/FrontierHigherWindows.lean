import OppermannP2.InitialCertificate.FrontierSegmentProduct

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

local macro "higherWindow% " source:term : term =>
  `(SegmentPrimes.verify_window_upper _ _ _
    (primeGapTree% $source) (primeGapInverse% $source)
    (by decide) (Nat.sqrt_lt'.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel))

theorem frontierWindow10 : PrimeWindow 30786325579072 30786443285558 448 :=
  higherWindow% (include_str ".."/".."/"initial-data"/"frontier-10.cert")

theorem frontierWindow11 : PrimeWindow 61572651156800 61572850255812 448 :=
  higherWindow% (include_str ".."/".."/"initial-data"/"frontier-11.cert")

end OppermannP2.InitialCertificate
