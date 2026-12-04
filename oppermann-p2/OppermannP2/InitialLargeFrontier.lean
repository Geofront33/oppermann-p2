import OppermannP2.InitialFrontier
import OppermannP2.InitialCertificate.FrontierLowWindows
import OppermannP2.InitialCertificate.FrontierUpperWindows

namespace OppermannP2.InitialCertificate

/-- Prime or distinct-semiprime witnesses in both open half-intervals through 2^35. -/
theorem through34359738368 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 34359738368) : HoldsAt n := by
  by_cases h0 : n ≤ 134217728
  · exact through134217728 hn h0
  by_cases h1 : n ≤ 268435456
  · exact of_local_window (lo := 134217728) frontierLowWindow1 frontierWindow1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h1
  by_cases h2 : n ≤ 536870912
  · exact of_local_window (lo := 268435456) frontierLowWindow1 frontierWindow2
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h2
  by_cases h3 : n ≤ 1073741824
  · exact of_local_window (lo := 536870912) frontierLowWindow2 frontierWindow3
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h3
  by_cases h4 : n ≤ 2147483648
  · exact of_local_window (lo := 1073741824) frontierLowWindow3 frontierWindow4
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h4
  by_cases h5 : n ≤ 4294967296
  · exact of_local_window (lo := 2147483648) frontierLowWindow3 frontierWindow5
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h5
  by_cases h6 : n ≤ 8589934592
  · exact of_local_window (lo := 4294967296) frontierLowWindow4 frontierWindow6
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h6
  by_cases h7 : n ≤ 17179869184
  · exact of_local_window (lo := 8589934592) frontierLowWindow5 frontierWindow7
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) h7
  exact of_local_window (lo := 17179869184) frontierLowWindow6 frontierWindow8
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

/-- Conditional access to the original finite range, with its initial interval discharged
through the new verified cutoff. -/
theorem holdsAt_through_finite_range_from_large_prefix
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    (remaining : ∀ n : ℕ, 34359738368 < n → n ≤ 70500000000000 → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 39000000000000000) : HoldsAt n :=
  holdsAt_through_finite_range primeGap (fun m hm htop => by
    by_cases h : m ≤ 34359738368
    · exact through34359738368 hm h
    · exact remaining m (lt_of_not_ge h) htop) hn hu

#print axioms through34359738368

end OppermannP2.InitialCertificate
