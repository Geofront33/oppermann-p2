import CoarseProfileReplay.Width1932Cutoff256
import OppermannP2.Analytic.D9CoarseLevels597ThreeQuarterMixed
import OppermannP2.Analytic.TailPrimeInputsRH

/-! Physical Rosser supports at the cutoff of the height 597ThreeQuarterMixed band. -/

namespace OppermannP2.D9Terminal.H597ThreeQuarterMixed

open Finset LegendreP2 LegendreP2.Rosser.Groups
open DyadicBlockMachine.PriceWords
open DyadicPrimeMass (Theta4)
open OppermannP2.D9CoarseProfile
open private levelsData from OppermannP2.Analytic.D9CoarseLevels597ThreeQuarterMixed

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

noncomputable abbrev physicalProfile := CoarseProfileReplay.Width1932Cutoff256.profile

private theorem all_levels_fit : levelsData.toList.all (fun j => decide (j < 1932)) = true := by
  decide +kernel

theorem profile_level_fit (i : ℕ) : level i < 1932 := by
  unfold level
  cases h : levelsData[i-64]? with
  | none => simp
  | some j =>
    have mem : levelsData.toList[i-64]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp all_levels_fit j (List.mem_of_getElem? mem))

theorem physical_support (theta : Theta4) {s j : ℕ} (low : 3 ≤ s) (high : s ≤ 15) (fit : j < 1932) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 256) true j ≤
      val (physicalProfile s j) := by
  exact CoarseProfileReplay.Width1932Cutoff256.bound theta low high fit

#print axioms physical_support

end OppermannP2.D9Terminal.H597ThreeQuarterMixed
