import OppermannP2.InitialLargeFrontier
import OppermannP2.InitialCertificate.FrontierProducts

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

private noncomputable def anchorsP := primeGapTree%
  (include_str ".."/"initial-data"/"frontier-p7.cert")
private noncomputable def inverseP := primeGapInverse%
  (include_str ".."/"initial-data"/"frontier-p7.cert")

theorem frontierLowWindow7 : PrimeWindow 0 102000000 220 := by
  have next : PrimeWindow 75000000 102000000 220 :=
    verify_window_factor _ _ _ 14 (factorValue% 14) anchorsP inverseP
      (factorIdentity% 14) (by decide)
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  intro t hlo hhi
  by_cases h : t < 75000000
  · exact frontierLowWindow6 t hlo h
  · exact next t (by omega) hhi

theorem frontierWindow9 : PrimeWindow 17588480001248 17588537648821 416 :=
  frontierWindow% 22 (include_str ".."/"initial-data"/"frontier-9.cert")

theorem through42280000000 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 42280000000) : HoldsAt n := by
  by_cases h : n ≤ 34359738368
  · exact through34359738368 hn h
  · exact of_local_window (lo := 34359738368) frontierLowWindow7 frontierWindow9
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

#print axioms through42280000000

end OppermannP2.InitialCertificate
