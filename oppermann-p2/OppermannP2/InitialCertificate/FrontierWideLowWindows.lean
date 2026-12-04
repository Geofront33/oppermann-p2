import OppermannP2.InitialDoubledFrontier
import OppermannP2.InitialCertificate.FrontierFourthProduct

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

private theorem first : PrimeWindow 637000000 784000000 368 :=
  frontierWindow% 16 (include_str ".."/".."/"initial-data"/"frontier-p12.cert")

private theorem second : PrimeWindow 784000000 931000000 368 :=
  frontierWindow% 16 (include_str ".."/".."/"initial-data"/"frontier-p13.cert")

private theorem last : PrimeWindow 931000000 1078000000 368 :=
  frontierWindow% 16 (include_str ".."/".."/"initial-data"/"frontier-p14.cert")

theorem frontierLowWindow11 : PrimeWindow 0 1078000000 368 := by
  intro t hlo hhi
  by_cases h : t < 637000000
  · obtain ⟨p, pr, pl, pu⟩ := frontierLowWindow10 t hlo h
    exact ⟨p, pr, pl, by omega⟩
  by_cases hf : t < 784000000
  · exact first t (by omega) hf
  by_cases hs : t < 931000000
  · exact second t (by omega) hs
  exact last t (by omega) hhi

end OppermannP2.InitialCertificate
