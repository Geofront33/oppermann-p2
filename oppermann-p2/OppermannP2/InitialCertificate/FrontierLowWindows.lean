import OppermannP2.InitialCertificate.FrontierWindows

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem extend_low {mid hi oldGap gap : ℕ} (first : PrimeWindow 0 mid oldGap)
    (next : PrimeWindow mid hi gap) (hg : oldGap ≤ gap) : PrimeWindow 0 hi gap := by
  intro t hlo hhi
  by_cases ht : t < mid
  · obtain ⟨q, hp, hq, hu⟩ := first t hlo ht
    exact ⟨q, hp, hq, hu.trans (Nat.add_le_add_left hg _)⟩
  · exact next t (Nat.le_of_not_gt ht) hhi

local macro "lowWindow% " k:num source:term : term =>
  `(verify_window_factor _ _ _ $k (factorValue% $k)
    (primeGapTree% $source) (primeGapInverse% $source) (factorIdentity% $k) (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel))

theorem frontierLowWindow1 : PrimeWindow 0 1300000 114 :=
  extend_low frontierLowWindow
    (lowWindow% 11 (include_str ".."/".."/"initial-data"/"frontier-p1.cert")) (by decide)

theorem frontierLowWindow2 : PrimeWindow 0 2700000 148 :=
  extend_low frontierLowWindow1
    (lowWindow% 11 (include_str ".."/".."/"initial-data"/"frontier-p2.cert")) (by decide)

theorem frontierLowWindow3 : PrimeWindow 0 10500000 154 :=
  extend_low frontierLowWindow2
    (lowWindow% 12 (include_str ".."/".."/"initial-data"/"frontier-p3.cert")) (by decide)

theorem frontierLowWindow4 : PrimeWindow 0 20800000 180 :=
  extend_low frontierLowWindow3
    (lowWindow% 13 (include_str ".."/".."/"initial-data"/"frontier-p4.cert")) (by decide)

theorem frontierLowWindow5 : PrimeWindow 0 35000000 210 :=
  extend_low frontierLowWindow4
    (lowWindow% 13 (include_str ".."/".."/"initial-data"/"frontier-p5.cert")) (by decide)

theorem frontierLowWindow6 : PrimeWindow 0 75000000 220 :=
  extend_low frontierLowWindow5
    (lowWindow% 14 (include_str ".."/".."/"initial-data"/"frontier-p6.cert")) (by decide)

end OppermannP2.InitialCertificate
