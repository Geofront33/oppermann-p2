import OppermannP2.InitialCertificate.FrontierWideLowWindows

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

private noncomputable def anchors := primeGapTree%
  (include_str ".."/"initial-data"/"frontier-13.cert")
private noncomputable def inverse := primeGapInverse%
  (include_str ".."/"initial-data"/"frontier-13.cert")

theorem frontierWindow13 : PrimeWindow 280375465084410 280375847952133 510 :=
  SegmentPrimes.window_from_basis _ _ _ (2 ^ 24) SegmentPrimes.fourthFactorProduct anchors inverse
    SegmentPrimes.fourthFactorProduct_dvd (by decide) (Nat.sqrt_lt'.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem primeGapBound1078000000 : HasPrimeGapBound 1078000000 368 :=
  fun x _ h => frontierLowWindow11 x (Nat.zero_le _) h

/-- Prime or distinct-semiprime witnesses in both open half-intervals through 2^39. -/
theorem through549755813888 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 549755813888) : HoldsAt n := by
  by_cases h : n ≤ 274877906944
  · exact through274877906944 hn h
  · exact of_local_window (lo := 274877906944) frontierLowWindow11 frontierWindow13
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

theorem holdsAt_through_finite_range_from_wide_prefix
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    (remaining : ∀ n : ℕ, 549755813888 < n → n ≤ 70500000000000 → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 39000000000000000) : HoldsAt n :=
  holdsAt_through_finite_range primeGap (fun m hm htop => by
    by_cases h : m ≤ 549755813888
    · exact through549755813888 hm h
    · exact remaining m (lt_of_not_ge h) htop) hn hu

#print axioms through549755813888

end OppermannP2.InitialCertificate
