import OppermannP2.InitialCertificate.FrontierHigherLowWindows
import OppermannP2.InitialCertificate.FrontierHigherWindows

namespace OppermannP2.InitialCertificate

/-- A verified uniform prime-gap bound in the entire range of the low windows. -/
theorem primeGapBound350000000 : HasPrimeGapBound 350000000 248 :=
  fun x _ h => frontierLowWindow9 x (Nat.zero_le _) h

/-- Both open half-intervals contain prime or distinct-semiprime witnesses through 2^37. -/
theorem through137438953472 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 137438953472) : HoldsAt n := by
  by_cases h : n ≤ 42280000000
  · exact through42280000000 hn h
  by_cases hnext : n ≤ 68719476736
  · exact of_local_window (lo := 42280000000) frontierLowWindow8 frontierWindow10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hnext
  exact of_local_window (lo := 68719476736) frontierLowWindow9 frontierWindow11
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

/-- Combine the verified initial interval with the two remaining finite inputs. -/
theorem holdsAt_through_finite_range_from_higher_prefix
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    (remaining : ∀ n : ℕ, 137438953472 < n → n ≤ 70500000000000 → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 39000000000000000) : HoldsAt n :=
  holdsAt_through_finite_range primeGap (fun m hm htop => by
    by_cases h : m ≤ 137438953472
    · exact through137438953472 hm h
    · exact remaining m (lt_of_not_ge h) htop) hn hu

#print axioms through137438953472

end OppermannP2.InitialCertificate
