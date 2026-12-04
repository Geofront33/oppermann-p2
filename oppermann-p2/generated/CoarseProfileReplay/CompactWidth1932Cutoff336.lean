import OppermannP2.Analytic.D9CoarseProfileRead
import OppermannP2.Analytic.TailPrimeInputsRH
import OppermannP2.Analytic.D9CoarseCompactProfile
import CoarseProfileReplay.CompactWidth1932Score336Channel1
import CoarseProfileReplay.CompactWidth1932Score336Channel2
import CoarseProfileReplay.CompactWidth1932Score336Channel3
import CoarseProfileReplay.CompactWidth1932Score336Channel4
import CoarseProfileReplay.CompactWidth1932Score336Channel5
import CoarseProfileReplay.CompactWidth1932Score336Channel6
import CoarseProfileReplay.CompactWidth1932Score336Channel7
import CoarseProfileReplay.CompactWidth1932Score336Channel8
import CoarseProfileReplay.CompactWidth1932Score336Channel9
import CoarseProfileReplay.CompactWidth1932Score336Channel10
import CoarseProfileReplay.CompactWidth1932Score336Channel11
import CoarseProfileReplay.CompactWidth1932Score336Channel12
import CoarseProfileReplay.CompactWidth1932Score336Channel13

/-! Certified ordinary support profiles at quarter score 336. -/

namespace CoarseProfileReplay.CompactWidth1932Cutoff336

open LegendreP2 LegendreP2.Rosser.Groups
open ModelBank VectorWords OppermannP2.D9CoarseProfile
open DyadicBlockMachine.PriceWords
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.TailPrimeInputsRH (rh)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

private def column1 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel1.at336
quoteCoarsePrefix% checked1 CoarseProfileReplay.CompactWidth1932Score336Channel1.at336
private def upper1 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel1.at336
private theorem upper_eq1 : column1.upper = upper1 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel1.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel1.txt"

private def column2 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel2.at336
quoteCoarsePrefix% checked2 CoarseProfileReplay.CompactWidth1932Score336Channel2.at336
private def upper2 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel2.at336
private theorem upper_eq2 : column2.upper = upper2 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel2.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel2.txt"

private def column3 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel3.at336
quoteCoarsePrefix% checked3 CoarseProfileReplay.CompactWidth1932Score336Channel3.at336
private def upper3 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel3.at336
private theorem upper_eq3 : column3.upper = upper3 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel3.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel3.txt"

private def column4 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel4.at336
quoteCoarsePrefix% checked4 CoarseProfileReplay.CompactWidth1932Score336Channel4.at336
private def upper4 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel4.at336
private theorem upper_eq4 : column4.upper = upper4 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel4.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel4.txt"

private def column5 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel5.at336
quoteCoarsePrefix% checked5 CoarseProfileReplay.CompactWidth1932Score336Channel5.at336
private def upper5 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel5.at336
private theorem upper_eq5 : column5.upper = upper5 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel5.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel5.txt"

private def column6 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel6.at336
quoteCoarsePrefix% checked6 CoarseProfileReplay.CompactWidth1932Score336Channel6.at336
private def upper6 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel6.at336
private theorem upper_eq6 : column6.upper = upper6 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel6.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel6.txt"

private def column7 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel7.at336
quoteCoarsePrefix% checked7 CoarseProfileReplay.CompactWidth1932Score336Channel7.at336
private def upper7 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel7.at336
private theorem upper_eq7 : column7.upper = upper7 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel7.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel7.txt"

private def column8 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel8.at336
quoteCoarsePrefix% checked8 CoarseProfileReplay.CompactWidth1932Score336Channel8.at336
private def upper8 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel8.at336
private theorem upper_eq8 : column8.upper = upper8 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel8.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel8.txt"

private def column9 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel9.at336
quoteCoarsePrefix% checked9 CoarseProfileReplay.CompactWidth1932Score336Channel9.at336
private def upper9 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel9.at336
private theorem upper_eq9 : column9.upper = upper9 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel9.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel9.txt"

private def column10 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel10.at336
quoteCoarsePrefix% checked10 CoarseProfileReplay.CompactWidth1932Score336Channel10.at336
private def upper10 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel10.at336
private theorem upper_eq10 : column10.upper = upper10 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel10.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel10.txt"

private def column11 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel11.at336
quoteCoarsePrefix% checked11 CoarseProfileReplay.CompactWidth1932Score336Channel11.at336
private def upper11 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel11.at336
private theorem upper_eq11 : column11.upper = upper11 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel11.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel11.txt"

private def column12 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel12.at336
quoteCoarsePrefix% checked12 CoarseProfileReplay.CompactWidth1932Score336Channel12.at336
private def upper12 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel12.at336
private theorem upper_eq12 : column12.upper = upper12 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel12.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel12.txt"

private def column13 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score336Channel13.at336
quoteCoarsePrefix% checked13 CoarseProfileReplay.CompactWidth1932Score336Channel13.at336
private def upper13 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score336Channel13.at336
private theorem upper_eq13 : column13.upper = upper13 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score336Channel13.at336 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff336Channel13.txt"

def profile (s j : ℕ) : ℕ :=
  match s with
  | 3 => (⟨0,upper1⟩ : Words).cell 1932 true j
  | 4 => (⟨0,upper2⟩ : Words).cell 1932 true j
  | 5 => (⟨0,upper3⟩ : Words).cell 1932 true j
  | 6 => (⟨0,upper4⟩ : Words).cell 1932 true j
  | 7 => (⟨0,upper5⟩ : Words).cell 1932 true j
  | 8 => (⟨0,upper6⟩ : Words).cell 1932 true j
  | 9 => (⟨0,upper7⟩ : Words).cell 1932 true j
  | 10 => (⟨0,upper8⟩ : Words).cell 1932 true j
  | 11 => (⟨0,upper9⟩ : Words).cell 1932 true j
  | 12 => (⟨0,upper10⟩ : Words).cell 1932 true j
  | 13 => (⟨0,upper11⟩ : Words).cell 1932 true j
  | 14 => (⟨0,upper12⟩ : Words).cell 1932 true j
  | 15 => (⟨0,upper13⟩ : Words).cell 1932 true j
  | _ => 0

private theorem upper_only (column : Words) (j : ℕ) :
    (⟨0,column.upper⟩ : Words).cell 1932 true j = column.cell 1932 true j := rfl

theorem bound (theta : Theta4) {s j : ℕ} (low : 3 ≤ s) (high : s ≤ 15) (fit : j < 1932) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 336) true j ≤
      val (profile s j) := by
  interval_cases s
  · change _ ≤ val ((⟨0,upper1⟩ : Words).cell 1932 true j)
    rw [← upper_eq1,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=3) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked1 fit
  · change _ ≤ val ((⟨0,upper2⟩ : Words).cell 1932 true j)
    rw [← upper_eq2,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=4) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked2 fit
  · change _ ≤ val ((⟨0,upper3⟩ : Words).cell 1932 true j)
    rw [← upper_eq3,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=5) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked3 fit
  · change _ ≤ val ((⟨0,upper4⟩ : Words).cell 1932 true j)
    rw [← upper_eq4,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=6) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked4 fit
  · change _ ≤ val ((⟨0,upper5⟩ : Words).cell 1932 true j)
    rw [← upper_eq5,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=7) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked5 fit
  · change _ ≤ val ((⟨0,upper6⟩ : Words).cell 1932 true j)
    rw [← upper_eq6,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=8) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked6 fit
  · change _ ≤ val ((⟨0,upper7⟩ : Words).cell 1932 true j)
    rw [← upper_eq7,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=9) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked7 fit
  · change _ ≤ val ((⟨0,upper8⟩ : Words).cell 1932 true j)
    rw [← upper_eq8,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=10) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked8 fit
  · change _ ≤ val ((⟨0,upper9⟩ : Words).cell 1932 true j)
    rw [← upper_eq9,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=11) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked9 fit
  · change _ ≤ val ((⟨0,upper10⟩ : Words).cell 1932 true j)
    rw [← upper_eq10,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=12) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked10 fit
  · change _ ≤ val ((⟨0,upper11⟩ : Words).cell 1932 true j)
    rw [← upper_eq11,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=13) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked11 fit
  · change _ ≤ val ((⟨0,upper12⟩ : Words).cell 1932 true j)
    rw [← upper_eq12,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=14) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked12 fit
  · change _ ≤ val ((⟨0,upper13⟩ : Words).cell 1932 true j)
    rw [← upper_eq13,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=336)
      (j:=j) (s:=15) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked13 fit

#print axioms bound

end CoarseProfileReplay.CompactWidth1932Cutoff336
