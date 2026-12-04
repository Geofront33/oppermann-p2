import OppermannP2.InitialCoverage
import OppermannP2.InitialCertificate.FrontierWindows

namespace OppermannP2.InitialCertificate

/-- The certified initial range through 2^27, with strict endpoints in each half. -/
theorem through134217728 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 134217728) : HoldsAt n := by
  by_cases h : n ≤ 67108864
  · exact through67108864 hn h
  · exact of_local_window (lo := 67108864) frontierLowWindow frontierWindow0
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

end OppermannP2.InitialCertificate
