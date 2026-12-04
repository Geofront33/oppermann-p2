import OppermannP2.Analytic.D9WeightedBand590Analytic
import OppermannP2.Analytic.D9WeightedBand590HalfReuse
import OppermannP2.Analytic.D9WeightedBand591Reuse
import OppermannP2.Analytic.D9WeightedBand591HalfReuse
import OppermannP2.Analytic.D9WeightedBand592Reuse

namespace OppermannP2.D9Terminal

private theorem joinOverlappingQuarterBands {a b stopLeft c : ℕ} (overlap : b ≤ stopLeft)
    (left : ∀ {n : ℕ}, 2^a≤((n+1)^2-1)^4 → ((n+1)^2-1)^4<2^stopLeft → HoldsAt n)
    (right : ∀ {n : ℕ}, 2^b≤((n+1)^2-1)^4 → ((n+1)^2-1)^4<2^c → HoldsAt n)
    {n : ℕ} (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^c) : HoldsAt n := by
  by_cases before : ((n+1)^2-1)^4<2^b
  · exact left lo (before.trans_le (Nat.pow_le_pow_right (by decide) overlap))
  · exact right (le_of_not_gt before) hi

theorem weighted_2360_through2371 {n : ℕ}
    (lo : 2^2360≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^2371) : HoldsAt n :=
  joinOverlappingQuarterBands (by decide) H590Analytic.weighted_verified_band
    (joinOverlappingQuarterBands (by decide) H590HalfReuse.weighted_verified_band
      (joinOverlappingQuarterBands (by decide) H591Reuse.weighted_verified_band
        (joinOverlappingQuarterBands (by decide) H591HalfReuse.weighted_verified_band
          H592Reuse.weighted_verified_band))) lo hi

#print axioms weighted_2360_through2371

end OppermannP2.D9Terminal
