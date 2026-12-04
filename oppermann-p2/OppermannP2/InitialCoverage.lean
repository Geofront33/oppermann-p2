import OppermannP2.InitialCertificate
import OppermannP2.Finite
import OppermannP2.InitialCertificate.WindowGroup0
import OppermannP2.InitialCertificate.WindowGroup1
import OppermannP2.InitialCertificate.WindowGroup2

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem short_low_window : PrimeWindow 0 16384 56 := proveWindow% 0 16384 56

private theorem longer_low_window : PrimeWindow 0 155000 72 := proveWindow% 0 155000 72

/-- The two half-intervals have prime or semiprime witnesses for every integer from 2
through 2^26. All prime-window hypotheses are discharged by Lean-checked certificates. -/
theorem through67108864 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 67108864) : HoldsAt n := by
  by_cases small : n ≤ 150000
  · exact through150000 hn small
  by_cases band0 : n ≤ 225000
  · exact of_local_window (lo := 150000) short_low_window localWindow0
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band0
  by_cases band1 : n ≤ 337500
  · exact of_local_window (lo := 225000) short_low_window localWindow1
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band1
  by_cases band2 : n ≤ 506250
  · exact of_local_window (lo := 337500) short_low_window localWindow2
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band2
  by_cases band3 : n ≤ 759375
  · exact of_local_window (lo := 506250) short_low_window localWindow3
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band3
  by_cases band4 : n ≤ 1139062
  · exact of_local_window (lo := 759375) short_low_window localWindow4
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band4
  by_cases band5 : n ≤ 1708593
  · exact of_local_window (lo := 1139062) short_low_window localWindow5
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band5
  by_cases band6 : n ≤ 2562889
  · exact of_local_window (lo := 1708593) short_low_window localWindow6
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band6
  by_cases band7 : n ≤ 3844333
  · exact of_local_window (lo := 2562889) short_low_window localWindow7
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band7
  by_cases band8 : n ≤ 5766499
  · exact of_local_window (lo := 3844333) longer_low_window localWindow8
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band8
  by_cases band9 : n ≤ 8649748
  · exact of_local_window (lo := 5766499) longer_low_window localWindow9
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band9
  by_cases band10 : n ≤ 12974622
  · exact of_local_window (lo := 8649748) longer_low_window localWindow10
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band10
  by_cases band11 : n ≤ 19461933
  · exact of_local_window (lo := 12974622) longer_low_window localWindow11
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band11
  by_cases band12 : n ≤ 29192899
  · exact of_local_window (lo := 19461933) longer_low_window localWindow12
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band12
  by_cases band13 : n ≤ 43789348
  · exact of_local_window (lo := 29192899) longer_low_window localWindow13
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) band13
  exact of_local_window (lo := 43789348) longer_low_window localWindow14
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) hn (by omega) hu

/-- Extend the certified prefix using only the remaining part of the small-range
input and the prime-gap bound used in the original finite-range reduction. -/
theorem holdsAt_through_finite_range_from_checked_prefix
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    (remaining : ∀ n : ℕ, 67108864 < n → n ≤ 70500000000000 → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 39000000000000000) : HoldsAt n :=
  holdsAt_through_finite_range primeGap (fun m hm htop => by
    by_cases h : m ≤ 67108864
    · exact through67108864 hm h
    · exact remaining m (lt_of_not_ge h) htop) hn hu

end OppermannP2.InitialCertificate
