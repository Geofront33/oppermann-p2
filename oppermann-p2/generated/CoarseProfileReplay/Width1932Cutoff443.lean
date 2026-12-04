import OppermannP2.Analytic.D9CoarseProfileRead
import OppermannP2.Analytic.TailPrimeInputsRH
import CoarseProfileReplay.Width1932Score500Channel1
import CoarseProfileReplay.Width1932Score500Channel2
import CoarseProfileReplay.Width1932Score500Channel3
import CoarseProfileReplay.Width1932Score500Channel4
import CoarseProfileReplay.Width1932Score500Channel5
import CoarseProfileReplay.Width1932Score500Channel6
import CoarseProfileReplay.Width1932Score500Channel7
import CoarseProfileReplay.Width1932Score500Channel8
import CoarseProfileReplay.Width1932Score500Channel9
import CoarseProfileReplay.Width1932Score500Channel10
import CoarseProfileReplay.Width1932Score500Channel11
import CoarseProfileReplay.Width1932Score500Channel12
import CoarseProfileReplay.Width1932Score500Channel13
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

/-! Certified ordinary support profiles at quarter score 443. -/

namespace CoarseProfileReplay.Width1932Cutoff443

open LegendreP2 LegendreP2.Rosser.Groups
open ModelBank VectorWords OppermannP2.D9CoarseProfile
open DyadicBlockMachine.PriceWords
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.TailPrimeInputsRH (rh)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

private def column1 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel1.at443
private theorem checked1 :
    segment (parameters 1932 (fun _ _ => 2^53)) 1 0 (initial 1932 1) 443 = some column1 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel1.spec 1 364 79 (initial 1932 1)
    CoarseProfileReplay.Width1932Score364Channel1.terminal column1 CoarseProfileReplay.Width1932Score364Channel1.checked CoarseProfileReplay.Width1932Score500Channel1.at443
private def upper1 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel1.at443
private theorem upper_eq1 : column1.upper = upper1 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel1.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel1.txt"

private def column2 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel2.at443
private theorem checked2 :
    segment (parameters 1932 (fun _ _ => 2^53)) 2 0 (initial 1932 2) 443 = some column2 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel2.spec 2 364 79 (initial 1932 2)
    CoarseProfileReplay.Width1932Score364Channel2.terminal column2 CoarseProfileReplay.Width1932Score364Channel2.checked CoarseProfileReplay.Width1932Score500Channel2.at443
private def upper2 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel2.at443
private theorem upper_eq2 : column2.upper = upper2 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel2.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel2.txt"

private def column3 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel3.at443
private theorem checked3 :
    segment (parameters 1932 (fun _ _ => 2^53)) 3 0 (initial 1932 3) 443 = some column3 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel3.spec 3 364 79 (initial 1932 3)
    CoarseProfileReplay.Width1932Score364Channel3.terminal column3 CoarseProfileReplay.Width1932Score364Channel3.checked CoarseProfileReplay.Width1932Score500Channel3.at443
private def upper3 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel3.at443
private theorem upper_eq3 : column3.upper = upper3 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel3.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel3.txt"

private def column4 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel4.at443
private theorem checked4 :
    segment (parameters 1932 (fun _ _ => 2^53)) 4 0 (initial 1932 4) 443 = some column4 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel4.spec 4 364 79 (initial 1932 4)
    CoarseProfileReplay.Width1932Score364Channel4.terminal column4 CoarseProfileReplay.Width1932Score364Channel4.checked CoarseProfileReplay.Width1932Score500Channel4.at443
private def upper4 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel4.at443
private theorem upper_eq4 : column4.upper = upper4 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel4.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel4.txt"

private def column5 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel5.at443
private theorem checked5 :
    segment (parameters 1932 (fun _ _ => 2^53)) 5 0 (initial 1932 5) 443 = some column5 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel5.spec 5 364 79 (initial 1932 5)
    CoarseProfileReplay.Width1932Score364Channel5.terminal column5 CoarseProfileReplay.Width1932Score364Channel5.checked CoarseProfileReplay.Width1932Score500Channel5.at443
private def upper5 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel5.at443
private theorem upper_eq5 : column5.upper = upper5 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel5.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel5.txt"

private def column6 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel6.at443
private theorem checked6 :
    segment (parameters 1932 (fun _ _ => 2^53)) 6 0 (initial 1932 6) 443 = some column6 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel6.spec 6 364 79 (initial 1932 6)
    CoarseProfileReplay.Width1932Score364Channel6.terminal column6 CoarseProfileReplay.Width1932Score364Channel6.checked CoarseProfileReplay.Width1932Score500Channel6.at443
private def upper6 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel6.at443
private theorem upper_eq6 : column6.upper = upper6 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel6.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel6.txt"

private def column7 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel7.at443
private theorem checked7 :
    segment (parameters 1932 (fun _ _ => 2^53)) 7 0 (initial 1932 7) 443 = some column7 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel7.spec 7 364 79 (initial 1932 7)
    CoarseProfileReplay.Width1932Score364Channel7.terminal column7 CoarseProfileReplay.Width1932Score364Channel7.checked CoarseProfileReplay.Width1932Score500Channel7.at443
private def upper7 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel7.at443
private theorem upper_eq7 : column7.upper = upper7 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel7.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel7.txt"

private def column8 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel8.at443
private theorem checked8 :
    segment (parameters 1932 (fun _ _ => 2^53)) 8 0 (initial 1932 8) 443 = some column8 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel8.spec 8 364 79 (initial 1932 8)
    CoarseProfileReplay.Width1932Score364Channel8.terminal column8 CoarseProfileReplay.Width1932Score364Channel8.checked CoarseProfileReplay.Width1932Score500Channel8.at443
private def upper8 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel8.at443
private theorem upper_eq8 : column8.upper = upper8 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel8.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel8.txt"

private def column9 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel9.at443
private theorem checked9 :
    segment (parameters 1932 (fun _ _ => 2^53)) 9 0 (initial 1932 9) 443 = some column9 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel9.spec 9 364 79 (initial 1932 9)
    CoarseProfileReplay.Width1932Score364Channel9.terminal column9 CoarseProfileReplay.Width1932Score364Channel9.checked CoarseProfileReplay.Width1932Score500Channel9.at443
private def upper9 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel9.at443
private theorem upper_eq9 : column9.upper = upper9 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel9.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel9.txt"

private def column10 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel10.at443
private theorem checked10 :
    segment (parameters 1932 (fun _ _ => 2^53)) 10 0 (initial 1932 10) 443 = some column10 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel10.spec 10 364 79 (initial 1932 10)
    CoarseProfileReplay.Width1932Score364Channel10.terminal column10 CoarseProfileReplay.Width1932Score364Channel10.checked CoarseProfileReplay.Width1932Score500Channel10.at443
private def upper10 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel10.at443
private theorem upper_eq10 : column10.upper = upper10 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel10.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel10.txt"

private def column11 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel11.at443
private theorem checked11 :
    segment (parameters 1932 (fun _ _ => 2^53)) 11 0 (initial 1932 11) 443 = some column11 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel11.spec 11 364 79 (initial 1932 11)
    CoarseProfileReplay.Width1932Score364Channel11.terminal column11 CoarseProfileReplay.Width1932Score364Channel11.checked CoarseProfileReplay.Width1932Score500Channel11.at443
private def upper11 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel11.at443
private theorem upper_eq11 : column11.upper = upper11 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel11.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel11.txt"

private def column12 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel12.at443
private theorem checked12 :
    segment (parameters 1932 (fun _ _ => 2^53)) 12 0 (initial 1932 12) 443 = some column12 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel12.spec 12 364 79 (initial 1932 12)
    CoarseProfileReplay.Width1932Score364Channel12.terminal column12 CoarseProfileReplay.Width1932Score364Channel12.checked CoarseProfileReplay.Width1932Score500Channel12.at443
private def upper12 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel12.at443
private theorem upper_eq12 : column12.upper = upper12 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel12.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel12.txt"

private def column13 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel13.at443
private theorem checked13 :
    segment (parameters 1932 (fun _ _ => 2^53)) 13 0 (initial 1932 13) 443 = some column13 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel13.spec 13 364 79 (initial 1932 13)
    CoarseProfileReplay.Width1932Score364Channel13.terminal column13 CoarseProfileReplay.Width1932Score364Channel13.checked CoarseProfileReplay.Width1932Score500Channel13.at443
private def upper13 : ℕ := coarseUpperLane% CoarseProfileReplay.Width1932Score500Channel13.at443
private theorem upper_eq13 : column13.upper = upper13 := rfl

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel13.at443 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff443Channel13.txt"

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
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 443) true j ≤
      val (profile s j) := by
  interval_cases s
  · change _ ≤ val ((⟨0,upper1⟩ : Words).cell 1932 true j)
    rw [← upper_eq1,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=3) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked1 fit
  · change _ ≤ val ((⟨0,upper2⟩ : Words).cell 1932 true j)
    rw [← upper_eq2,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=4) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked2 fit
  · change _ ≤ val ((⟨0,upper3⟩ : Words).cell 1932 true j)
    rw [← upper_eq3,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=5) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked3 fit
  · change _ ≤ val ((⟨0,upper4⟩ : Words).cell 1932 true j)
    rw [← upper_eq4,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=6) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked4 fit
  · change _ ≤ val ((⟨0,upper5⟩ : Words).cell 1932 true j)
    rw [← upper_eq5,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=7) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked5 fit
  · change _ ≤ val ((⟨0,upper6⟩ : Words).cell 1932 true j)
    rw [← upper_eq6,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=8) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked6 fit
  · change _ ≤ val ((⟨0,upper7⟩ : Words).cell 1932 true j)
    rw [← upper_eq7,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=9) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked7 fit
  · change _ ≤ val ((⟨0,upper8⟩ : Words).cell 1932 true j)
    rw [← upper_eq8,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=10) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked8 fit
  · change _ ≤ val ((⟨0,upper9⟩ : Words).cell 1932 true j)
    rw [← upper_eq9,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=11) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked9 fit
  · change _ ≤ val ((⟨0,upper10⟩ : Words).cell 1932 true j)
    rw [← upper_eq10,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=12) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked10 fit
  · change _ ≤ val ((⟨0,upper11⟩ : Words).cell 1932 true j)
    rw [← upper_eq11,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=13) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked11 fit
  · change _ ≤ val ((⟨0,upper12⟩ : Words).cell 1932 true j)
    rw [← upper_eq12,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=14) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked12 fit
  · change _ ≤ val ((⟨0,upper13⟩ : Words).cell 1932 true j)
    rw [← upper_eq13,upper_only]
    exact ordinary_support_of_run rh theta (levels:=1932) (z:=443)
      (j:=j) (s:=15) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked13 fit

#print axioms bound

end CoarseProfileReplay.Width1932Cutoff443
