import OppermannP2.Analytic.D9CoarseProfile
import OppermannP2.Analytic.AdaptiveD9CompactPackets

/-! Ordinary Rosser support with the checked compact reciprocal coefficients. -/

namespace OppermannP2.D9CoarseProfile

open LegendreP2 LegendreP2.Rosser LegendreP2.Rosser.Groups
open ModelBank VectorWords DyadicBlockMachine.PriceWords

def compactParameters (levels : ℕ) (peak : ℕ → ℕ → ℕ) : ModelBank.Parameters :=
  {parameters levels peak with packet := AdaptiveD9CompactPackets.packet}

theorem ordinary_support_of_compact_run {levels z j s : ℕ} (peak : ℕ → ℕ → ℕ)
    (wide : ModelBank.length ≤ levels) (top : z ≤ 8192) (left : 3 ≤ s) (right : s ≤ 15)
    {final : Words}
    (done_ : segment (compactParameters levels peak) (s-2) 0 (initial levels (s-2)) z = some final)
    (lev : j < levels) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip z) true j ≤
      DyadicBlockMachine.PriceWords.val (final.cell levels true j) := by
  apply ordinary_support_of_packets (compactParameters levels peak) _ _ wide left right done_ lev
  · exact fun _ h => AdaptiveD9CompactPackets.sound_and_skip_to8192 (h.trans top)
  · funext v k
    simp [Generic.mask,compactParameters,parameters]

#print axioms ordinary_support_of_compact_run

end OppermannP2.D9CoarseProfile
