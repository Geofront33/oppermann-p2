import LegendreP2.Initial

namespace OppermannP2.AdaptiveInitial

open LegendreP2 FiniteCheck

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def anchors := primeGapTree% (include_str "adaptive-primes.cert")
private noncomputable def inverse := primeGapInverse% (include_str "adaptive-primes.cert")

theorem highQuotientWindow : PrimeWindow 4096 2650000 148 :=
  Initial.verify_window _ _ _ 11 anchors inverse (by decide)
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

private theorem lowQuotientWindow : PrimeWindow 0 4096 148 := proveWindow% 0 4096 148

theorem quotientWindow : PrimeWindow 0 2650000 148 := by
  intro x hx hhi
  by_cases low : x < 4096
  · exact lowQuotientWindow x hx low
  · exact highQuotientWindow x (by omega) hhi

theorem factorWindow : PrimeWindow 0 110 8 := proveWindow% 0 110 8

#print axioms quotientWindow
#print axioms factorWindow

end OppermannP2.AdaptiveInitial
