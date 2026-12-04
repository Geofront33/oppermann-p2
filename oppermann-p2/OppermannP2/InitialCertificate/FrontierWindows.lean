import LegendreP2.InitialFactorials

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def lowAnchors := primeGapTree%
  (include_str ".."/".."/"initial-data"/"frontier-low.cert")
private noncomputable def lowInverse := primeGapInverse%
  (include_str ".."/".."/"initial-data"/"frontier-low.cert")

private theorem lowUpper : PrimeWindow 1000 350000 86 :=
  verify_window _ _ _ 10 lowAnchors lowInverse (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

theorem frontierLowWindow : PrimeWindow 0 350000 86 := by
  have initial : PrimeWindow 0 1000 86 := proveWindow% 0 1000 86
  intro t hlo hhi
  by_cases h : t < 1000
  · exact initial t hlo h
  · exact lowUpper t (Nat.le_of_not_gt h) hhi

private noncomputable def anchors0 := primeGapTree%
  (include_str ".."/".."/"initial-data"/"frontier-0.cert")
private noncomputable def inverse0 := primeGapInverse%
  (include_str ".."/".."/"initial-data"/"frontier-0.cert")

theorem frontierWindow0 : PrimeWindow 60129543488 60198665035 448 :=
  verify_window_factor _ _ _ 18 (factorValue% 18) anchors0 inverse0
    (factorIdentity% 18) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

end OppermannP2.InitialCertificate
