import CoarseProfileReplay.Width1932Score364Channel1
import CoarseProfileReplay.Width1932Score364Channel2
import CoarseProfileReplay.Width1932Score364Channel3
import CoarseProfileReplay.Width1932Score364Channel4
import CoarseProfileReplay.Width1932Score364Channel5
import CoarseProfileReplay.Width1932Score364Channel6
import CoarseProfileReplay.Width1932Score364Channel7
import CoarseProfileReplay.Width1932Score364Channel8
import CoarseProfileReplay.Width1932Score364Channel9
import CoarseProfileReplay.Width1932Score364Channel10
import CoarseProfileReplay.Width1932Score364Channel11
import CoarseProfileReplay.Width1932Score364Channel12
import CoarseProfileReplay.Width1932Score364Channel13

import OppermannP2.Analytic.D9CoarseGeometry901
import OppermannP2.Analytic.TailPrimeInputsRH

/-! Physical Rosser supports at the cutoff of the height 901 pilot. -/

namespace OppermannP2.D9Terminal.H901

open Finset LegendreP2 LegendreP2.Rosser.Groups
open DyadicBlockMachine.PriceWords
open DyadicPrimeMass (Theta4)
open OppermannP2.D9CoarseProfile
open private levelsData from OppermannP2.Analytic.D9CoarseLevels901

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

noncomputable def physicalProfile (s j : ℕ) : ℕ :=
  match s with
  | 3 => CoarseProfileReplay.Width1932Score364Channel1.terminal.cell 1932 true j
  | 4 => CoarseProfileReplay.Width1932Score364Channel2.terminal.cell 1932 true j
  | 5 => CoarseProfileReplay.Width1932Score364Channel3.terminal.cell 1932 true j
  | 6 => CoarseProfileReplay.Width1932Score364Channel4.terminal.cell 1932 true j
  | 7 => CoarseProfileReplay.Width1932Score364Channel5.terminal.cell 1932 true j
  | 8 => CoarseProfileReplay.Width1932Score364Channel6.terminal.cell 1932 true j
  | 9 => CoarseProfileReplay.Width1932Score364Channel7.terminal.cell 1932 true j
  | 10 => CoarseProfileReplay.Width1932Score364Channel8.terminal.cell 1932 true j
  | 11 => CoarseProfileReplay.Width1932Score364Channel9.terminal.cell 1932 true j
  | 12 => CoarseProfileReplay.Width1932Score364Channel10.terminal.cell 1932 true j
  | 13 => CoarseProfileReplay.Width1932Score364Channel11.terminal.cell 1932 true j
  | 14 => CoarseProfileReplay.Width1932Score364Channel12.terminal.cell 1932 true j
  | 15 => CoarseProfileReplay.Width1932Score364Channel13.terminal.cell 1932 true j
  | _ => 0

private theorem all_levels_fit : levelsData.toList.all (fun j => decide (j < 1932)) = true := by
  decide +kernel

theorem profile_level_fit (i : ℕ) : level i < 1932 := by
  unfold level
  cases h : levelsData[i-91]? with
  | none => simp
  | some j =>
    have mem : levelsData.toList[i-91]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp all_levels_fit j (List.mem_of_getElem? mem))

theorem physical_support (theta : Theta4) {s j : ℕ} (low : 3 ≤ s) (high : s ≤ 15) (fit : j < 1932) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 364) true j ≤
      val (physicalProfile s j) := by
  interval_cases s
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=3)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel1.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=4)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel2.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=5)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel3.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=6)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel4.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=7)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel5.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=8)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel6.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=9)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel7.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=10)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel8.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=11)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel9.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=12)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel10.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=13)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel11.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=14)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel12.checked fit
  · exact ordinary_support_of_run (levels:=1932) (z:=364) (j:=j) (s:=15)
      TailPrimeInputsRH.rh theta (fun _ _ => 2^53) (by decide) (by decide) (by decide) (by decide)
      CoarseProfileReplay.Width1932Score364Channel13.checked fit
#print axioms physical_support

end OppermannP2.D9Terminal.H901
