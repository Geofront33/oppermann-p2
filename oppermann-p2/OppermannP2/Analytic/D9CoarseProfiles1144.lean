import CoarseProfileReplay.Width2304Cutoff462
import OppermannP2.Analytic.D9CoarseGeometry1144
import OppermannP2.Analytic.TailPrimeInputsRH

/-! Physical Rosser supports at the cutoff of the height 1144 pilot. -/

namespace OppermannP2.D9Terminal.H1144

open Finset LegendreP2 LegendreP2.Rosser.Groups
open DyadicBlockMachine.PriceWords
open DyadicPrimeMass (Theta4)
open OppermannP2.D9CoarseProfile
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1144

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

noncomputable abbrev physicalProfile := CoarseProfileReplay.Width2304Cutoff462.profile

private theorem all_levels_fit : levelsData.toList.all (fun j => decide (j < 2304)) = true := by
  decide +kernel

theorem profile_level_fit (i : ℕ) : level i < 2304 := by
  unfold level
  cases h : levelsData[i-115]? with
  | none => simp
  | some j =>
    have mem : levelsData.toList[i-115]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp all_levels_fit j (List.mem_of_getElem? mem))

theorem physical_support (theta : Theta4) {s j : ℕ} (low : 3 ≤ s) (high : s ≤ 15) (fit : j < 2304) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 462) true j ≤
      val (physicalProfile s j) := by
  exact CoarseProfileReplay.Width2304Cutoff462.bound theta low high fit

#print axioms physical_support

end OppermannP2.D9Terminal.H1144
