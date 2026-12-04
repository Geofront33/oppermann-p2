import OppermannP2.Analytic.D9WeightedBand604HalfShifted
import OppermannP2.Analytic.D9WeightedBand605HalfShifted
import OppermannP2.Analytic.D9WeightedBand607Shifted
import OppermannP2.Analytic.D9WeightedBand608Shifted
import OppermannP2.Analytic.D9WeightedBand620
import OppermannP2.Analytic.D9WeightedBand620Wide
import OppermannP2.Analytic.D9WeightedBand622Sharp
import OppermannP2.Analytic.D9WeightedBand625Sharp
import OppermannP2.Analytic.D9WeightedBand628Sharp
import OppermannP2.Analytic.D9WeightedBand632Sharp
import OppermannP2.Analytic.D9WeightedBand635Wide

import OppermannP2.Analytic.D9WeightedBand636Sharp
import OppermannP2.Analytic.D9WeightedBand638Sharp
import OppermannP2.Analytic.D9WeightedBand641Sharp
import OppermannP2.Analytic.D9WeightedBand644Sharp

import OppermannP2.Analytic.D9WeightedBand610Sharp
import OppermannP2.Analytic.D9WeightedBand612Sharp
import OppermannP2.Analytic.D9WeightedBand614Sharp
import OppermannP2.Analytic.D9WeightedBand617Sharp

namespace OppermannP2.D9Terminal

private theorem joinQuarterBands {a b c : ℕ}
    (left : ∀ {n : ℕ}, 2^a≤((n+1)^2-1)^4 → ((n+1)^2-1)^4<2^b → HoldsAt n)
    (right : ∀ {n : ℕ}, 2^b≤((n+1)^2-1)^4 → ((n+1)^2-1)^4<2^c → HoldsAt n)
    {n : ℕ} (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^c) : HoldsAt n := by
  by_cases before : ((n+1)^2-1)^4<2^b
  · exact left lo before
  · exact right (le_of_not_gt before) hi

theorem weighted_2480_through2546 {n : ℕ}
    (lo : 2^2480≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2546) : HoldsAt n :=
  (joinQuarterBands H620.weighted_verified_band
    (joinQuarterBands H620Wide.weighted_verified_band
      (joinQuarterBands H622Sharp.weighted_verified_band
        (joinQuarterBands H625Sharp.weighted_verified_band
          (joinQuarterBands H628Sharp.weighted_verified_band
            (joinQuarterBands H632Sharp.weighted_verified_band H635Wide.weighted_verified_band)))))) lo hi

theorem weighted_2546_through2584 {n : ℕ}
    (lo : 2^2546≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2584) : HoldsAt n :=
  (joinQuarterBands H636Sharp.weighted_verified_band
    (joinQuarterBands H638Sharp.weighted_verified_band
      (joinQuarterBands H641Sharp.weighted_verified_band H644Sharp.weighted_verified_band))) lo hi

theorem weighted_2480_through2584 {n : ℕ}
    (lo : 2^2480≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2584) : HoldsAt n :=
  joinQuarterBands weighted_2480_through2546 weighted_2546_through2584 lo hi

theorem weighted_2440_through2480 {n : ℕ}
    (lo : 2^2440≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2480) : HoldsAt n :=
  (joinQuarterBands H610Sharp.weighted_verified_band
    (joinQuarterBands H612Sharp.weighted_verified_band
      (joinQuarterBands H614Sharp.weighted_verified_band H617Sharp.weighted_verified_band))) lo hi

theorem weighted_2440_through2584 {n : ℕ}
    (lo : 2^2440≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2584) : HoldsAt n :=
  joinQuarterBands weighted_2440_through2480 weighted_2480_through2584 lo hi

#print axioms weighted_2440_through2480
#print axioms weighted_2440_through2584

theorem weighted_2432_through2584 {n : ℕ}
    (lo : 2^2432≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2584) : HoldsAt n :=
  joinQuarterBands H608Shifted.weighted_verified_band weighted_2440_through2584 lo hi

#print axioms weighted_2432_through2584

theorem weighted_2418_through2584 {n : ℕ}
    (lo : 2^2418≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2584) : HoldsAt n :=
  (joinQuarterBands H604HalfShifted.weighted_verified_band
    (joinQuarterBands H605HalfShifted.weighted_verified_band
      (joinQuarterBands H607Shifted.weighted_verified_band weighted_2432_through2584))) lo hi

#print axioms weighted_2418_through2584

end OppermannP2.D9Terminal
