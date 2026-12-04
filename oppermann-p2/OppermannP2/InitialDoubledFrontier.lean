import OppermannP2.InitialCertificate.FrontierDoubledLowWindows

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck LegendreP2.Initial

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

private noncomputable def anchors := primeGapTree%
  (include_str ".."/"initial-data"/"frontier-12.cert")
private noncomputable def inverse := primeGapInverse%
  (include_str ".."/"initial-data"/"frontier-12.cert")

theorem frontierWindow12 : PrimeWindow 118747255801104 118747466313350 432 :=
  SegmentPrimes.verify_window_third _ _ _ anchors inverse
    (by decide) (Nat.sqrt_lt'.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem primeGapBound637000000 : HasPrimeGapBound 637000000 282 :=
  fun x _ h => frontierLowWindow10 x (Nat.zero_le _) h

/-- Prime or distinct-semiprime witnesses in both open half-intervals through 2^38. -/
theorem through274877906944 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 274877906944) : HoldsAt n := by
  by_cases h : n ≤ 137438953472
  · exact through137438953472 hn h
  · exact of_local_window (lo := 137438953472) frontierLowWindow10 frontierWindow12
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

theorem holdsAt_through_finite_range_from_doubled_prefix
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    (remaining : ∀ n : ℕ, 274877906944 < n → n ≤ 70500000000000 → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 39000000000000000) : HoldsAt n :=
  holdsAt_through_finite_range primeGap (fun m hm htop => by
    by_cases h : m ≤ 274877906944
    · exact through274877906944 hm h
    · exact remaining m (lt_of_not_ge h) htop) hn hu

#print axioms through274877906944

end OppermannP2.InitialCertificate
