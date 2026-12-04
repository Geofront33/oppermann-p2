import OppermannP2.Analytic.D9CoarseProfileRead
import OppermannP2.Analytic.TailPrimeInputsRH
import OppermannP2.Analytic.D9CoarseCompactProfile
import CoarseProfileReplay.CompactWidth1932Score333Channel1
import CoarseProfileReplay.CompactWidth1932Score333Channel2
import CoarseProfileReplay.CompactWidth1932Score333Channel3
import CoarseProfileReplay.CompactWidth1932Score333Channel4
import CoarseProfileReplay.CompactWidth1932Score333Channel5
import CoarseProfileReplay.CompactWidth1932Score333Channel6
import CoarseProfileReplay.CompactWidth1932Score333Channel7
import CoarseProfileReplay.CompactWidth1932Score333Channel8
import CoarseProfileReplay.CompactWidth1932Score333Channel9
import CoarseProfileReplay.CompactWidth1932Score333Channel10
import CoarseProfileReplay.CompactWidth1932Score333Channel11
import CoarseProfileReplay.CompactWidth1932Score333Channel12
import CoarseProfileReplay.CompactWidth1932Score333Channel13

/-! Certified ordinary support profiles at quarter score 333. -/

namespace CoarseProfileReplay.CompactWidth1932Cutoff333

open LegendreP2 LegendreP2.Rosser.Groups
open ModelBank VectorWords OppermannP2.D9CoarseProfile
open DyadicBlockMachine.PriceWords
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.TailPrimeInputsRH (rh)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

private def column1 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel1.at333
private theorem checked1 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 1 0 (initial 1932 1) 333 = some column1 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel1.checked
private def upper1 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel1.at333
private theorem upper_eq1 : column1.upper = upper1 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel1.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel1.txt"

private def column2 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel2.at333
private theorem checked2 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 2 0 (initial 1932 2) 333 = some column2 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel2.checked
private def upper2 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel2.at333
private theorem upper_eq2 : column2.upper = upper2 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel2.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel2.txt"

private def column3 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel3.at333
private theorem checked3 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 3 0 (initial 1932 3) 333 = some column3 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel3.checked
private def upper3 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel3.at333
private theorem upper_eq3 : column3.upper = upper3 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel3.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel3.txt"

private def column4 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel4.at333
private theorem checked4 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 4 0 (initial 1932 4) 333 = some column4 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel4.checked
private def upper4 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel4.at333
private theorem upper_eq4 : column4.upper = upper4 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel4.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel4.txt"

private def column5 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel5.at333
private theorem checked5 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 5 0 (initial 1932 5) 333 = some column5 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel5.checked
private def upper5 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel5.at333
private theorem upper_eq5 : column5.upper = upper5 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel5.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel5.txt"

private def column6 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel6.at333
private theorem checked6 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 6 0 (initial 1932 6) 333 = some column6 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel6.checked
private def upper6 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel6.at333
private theorem upper_eq6 : column6.upper = upper6 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel6.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel6.txt"

private def column7 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel7.at333
private theorem checked7 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 7 0 (initial 1932 7) 333 = some column7 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel7.checked
private def upper7 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel7.at333
private theorem upper_eq7 : column7.upper = upper7 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel7.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel7.txt"

private def column8 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel8.at333
private theorem checked8 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 8 0 (initial 1932 8) 333 = some column8 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel8.checked
private def upper8 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel8.at333
private theorem upper_eq8 : column8.upper = upper8 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel8.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel8.txt"

private def column9 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel9.at333
private theorem checked9 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 9 0 (initial 1932 9) 333 = some column9 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel9.checked
private def upper9 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel9.at333
private theorem upper_eq9 : column9.upper = upper9 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel9.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel9.txt"

private def column10 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel10.at333
private theorem checked10 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 10 0 (initial 1932 10) 333 = some column10 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel10.checked
private def upper10 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel10.at333
private theorem upper_eq10 : column10.upper = upper10 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel10.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel10.txt"

private def column11 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel11.at333
private theorem checked11 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 11 0 (initial 1932 11) 333 = some column11 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel11.checked
private def upper11 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel11.at333
private theorem upper_eq11 : column11.upper = upper11 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel11.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel11.txt"

private def column12 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel12.at333
private theorem checked12 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 12 0 (initial 1932 12) 333 = some column12 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel12.checked
private def upper12 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel12.at333
private theorem upper_eq12 : column12.upper = upper12 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel12.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel12.txt"

private def column13 : Words := coarseProfileWords% CoarseProfileReplay.CompactWidth1932Score333Channel13.at333
private theorem checked13 :
    segment (compactParameters 1932 (fun _ _ => 2^53)) 13 0 (initial 1932 13) 333 = some column13 :=
  CoarseProfileReplay.CompactWidth1932Score333Channel13.checked
private def upper13 : ℕ := coarseUpperLane% CoarseProfileReplay.CompactWidth1932Score333Channel13.at333
private theorem upper_eq13 : column13.upper = upper13 := rfl

exportCoarseProfile% CoarseProfileReplay.CompactWidth1932Score333Channel13.at333 1932 "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Cutoff333Channel13.txt"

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
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 333) true j ≤
      val (profile s j) := by
  interval_cases s
  · change _ ≤ val ((⟨0,upper1⟩ : Words).cell 1932 true j)
    rw [← upper_eq1,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=3) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked1 fit
  · change _ ≤ val ((⟨0,upper2⟩ : Words).cell 1932 true j)
    rw [← upper_eq2,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=4) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked2 fit
  · change _ ≤ val ((⟨0,upper3⟩ : Words).cell 1932 true j)
    rw [← upper_eq3,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=5) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked3 fit
  · change _ ≤ val ((⟨0,upper4⟩ : Words).cell 1932 true j)
    rw [← upper_eq4,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=6) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked4 fit
  · change _ ≤ val ((⟨0,upper5⟩ : Words).cell 1932 true j)
    rw [← upper_eq5,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=7) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked5 fit
  · change _ ≤ val ((⟨0,upper6⟩ : Words).cell 1932 true j)
    rw [← upper_eq6,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=8) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked6 fit
  · change _ ≤ val ((⟨0,upper7⟩ : Words).cell 1932 true j)
    rw [← upper_eq7,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=9) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked7 fit
  · change _ ≤ val ((⟨0,upper8⟩ : Words).cell 1932 true j)
    rw [← upper_eq8,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=10) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked8 fit
  · change _ ≤ val ((⟨0,upper9⟩ : Words).cell 1932 true j)
    rw [← upper_eq9,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=11) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked9 fit
  · change _ ≤ val ((⟨0,upper10⟩ : Words).cell 1932 true j)
    rw [← upper_eq10,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=12) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked10 fit
  · change _ ≤ val ((⟨0,upper11⟩ : Words).cell 1932 true j)
    rw [← upper_eq11,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=13) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked11 fit
  · change _ ≤ val ((⟨0,upper12⟩ : Words).cell 1932 true j)
    rw [← upper_eq12,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=14) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked12 fit
  · change _ ≤ val ((⟨0,upper13⟩ : Words).cell 1932 true j)
    rw [← upper_eq13,upper_only]
    exact ordinary_support_of_compact_run (levels:=1932) (z:=333)
      (j:=j) (s:=15) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked13 fit

#print axioms bound

end CoarseProfileReplay.CompactWidth1932Cutoff333
