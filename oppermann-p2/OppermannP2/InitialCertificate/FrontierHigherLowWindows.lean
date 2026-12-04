import OppermannP2.InitialBoundaryFrontier

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem widen {a b smallGap gap : ℕ} (wa : PrimeWindow 0 a smallGap)
    (wb : PrimeWindow a b gap) (increase : smallGap ≤ gap) : PrimeWindow 0 b gap := by
  intro t hlo hhi
  by_cases h : t < a
  · obtain ⟨p, hp, lo, hi⟩ := wa t hlo h
    exact ⟨p, hp, lo, hi.trans (Nat.add_le_add_left increase t)⟩
  · exact wb t (Nat.le_of_not_gt h) hhi

private noncomputable def anchorsP8 := primeGapTree%
  (include_str ".."/".."/"initial-data"/"frontier-p8.cert")
private noncomputable def inverseP8 := primeGapInverse%
  (include_str ".."/".."/"initial-data"/"frontier-p8.cert")

theorem frontierLowWindow8 : PrimeWindow 0 170000000 222 := by
  have step : PrimeWindow 102000000 170000000 222 :=
    verify_window_factor _ _ _ 14 (factorValue% 14) anchorsP8 inverseP8
      (factorIdentity% 14) (by decide)
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  exact widen frontierLowWindow7 step (by decide)

private noncomputable def anchorsP9 := primeGapTree%
  (include_str ".."/".."/"initial-data"/"frontier-p9.cert")
private noncomputable def inverseP9 := primeGapInverse%
  (include_str ".."/".."/"initial-data"/"frontier-p9.cert")

theorem frontierLowWindow9 : PrimeWindow 0 350000000 248 := by
  have step : PrimeWindow 170000000 350000000 248 :=
    verify_window_factor _ _ _ 15 (factorValue% 15) anchorsP9 inverseP9
      (factorIdentity% 15) (by decide)
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  exact widen frontierLowWindow8 step (by decide)

end OppermannP2.InitialCertificate
