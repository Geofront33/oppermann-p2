import OppermannP2.InitialHigherFrontier
import OppermannP2.InitialCertificate.FrontierThirdProduct

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

local macro "nextLowWindow% " source:term : term =>
  `(verify_window_factor _ _ _ 15 (factorValue% 15)
    (primeGapTree% $source) (primeGapInverse% $source) (factorIdentity% 15) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel))

private theorem lo : PrimeWindow 350000000 500000000 282 :=
  nextLowWindow% (include_str ".."/".."/"initial-data"/"frontier-p10.cert")

private theorem hi : PrimeWindow 500000000 637000000 282 :=
  nextLowWindow% (include_str ".."/".."/"initial-data"/"frontier-p11.cert")

theorem frontierLowWindow10 : PrimeWindow 0 637000000 282 := by
  intro t hlo hhi
  by_cases h : t < 350000000
  · obtain ⟨p, pr, pl, pu⟩ := frontierLowWindow9 t hlo h
    exact ⟨p, pr, pl, by omega⟩
  by_cases next : t < 500000000
  · exact lo t (by omega) next
  · exact hi t (by omega) hhi

end OppermannP2.InitialCertificate
