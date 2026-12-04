import OppermannP2.Analytic.D9WeightedBand592ThreeQuarterMixed
import OppermannP2.Analytic.D9WeightedBand594HalfMixed
import OppermannP2.Analytic.D9WeightedBand596QuarterMixed
import OppermannP2.Analytic.D9WeightedBand597ThreeQuarterMixed
import OppermannP2.Analytic.D9WeightedBand599QuarterMixed
import OppermannP2.Analytic.D9WeightedBand600ThreeQuarterMixed
import OppermannP2.Analytic.D9WeightedBand602QuarterMixed
import OppermannP2.Analytic.D9WeightedBand603HalfMixed

namespace OppermannP2.D9Terminal

private theorem joinQuarterBands {a b c : ℕ}
    (left : ∀ {n : ℕ}, 2^a ≤ ((n+1)^2-1)^4 → ((n+1)^2-1)^4 < 2^b → HoldsAt n)
    (right : ∀ {n : ℕ}, 2^b ≤ ((n+1)^2-1)^4 → ((n+1)^2-1)^4 < 2^c → HoldsAt n)
    {n : ℕ} (lo : 2^a ≤ ((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4 < 2^c) : HoldsAt n := by
  by_cases before : ((n+1)^2-1)^4 < 2^b
  · exact left lo before
  · exact right (le_of_not_gt before) hi

theorem weighted_2371_through2418 {n : ℕ}
    (lo : 2^2371 ≤ ((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4 < 2^2418) : HoldsAt n :=
  (joinQuarterBands H592ThreeQuarterMixed.weighted_verified_band
      (joinQuarterBands H594HalfMixed.weighted_verified_band
      (joinQuarterBands H596QuarterMixed.weighted_verified_band
      (joinQuarterBands H597ThreeQuarterMixed.weighted_verified_band
      (joinQuarterBands H599QuarterMixed.weighted_verified_band
      (joinQuarterBands H600ThreeQuarterMixed.weighted_verified_band
      (joinQuarterBands H602QuarterMixed.weighted_verified_band
      H603HalfMixed.weighted_verified_band))))))) lo hi

#print axioms weighted_2371_through2418

end OppermannP2.D9Terminal
