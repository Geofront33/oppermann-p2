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

/-! Certified ordinary support profiles at quarter score 438. -/

namespace CoarseProfileReplay.Width1932Cutoff438

open LegendreP2 LegendreP2.Rosser.Groups
open ModelBank VectorWords OppermannP2.D9CoarseProfile
open DyadicBlockMachine.PriceWords
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.TailPrimeInputsRH (rh)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

private def column1 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel1.at438
private theorem checked1 :
    segment (parameters 1932 (fun _ _ => 2^53)) 1 0 (initial 1932 1) 438 = some column1 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel1.spec 1 364 74 (initial 1932 1) CoarseProfileReplay.Width1932Score364Channel1.terminal column1 CoarseProfileReplay.Width1932Score364Channel1.checked CoarseProfileReplay.Width1932Score500Channel1.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel1.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel1.txt"

private def column2 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel2.at438
private theorem checked2 :
    segment (parameters 1932 (fun _ _ => 2^53)) 2 0 (initial 1932 2) 438 = some column2 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel2.spec 2 364 74 (initial 1932 2) CoarseProfileReplay.Width1932Score364Channel2.terminal column2 CoarseProfileReplay.Width1932Score364Channel2.checked CoarseProfileReplay.Width1932Score500Channel2.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel2.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel2.txt"

private def column3 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel3.at438
private theorem checked3 :
    segment (parameters 1932 (fun _ _ => 2^53)) 3 0 (initial 1932 3) 438 = some column3 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel3.spec 3 364 74 (initial 1932 3) CoarseProfileReplay.Width1932Score364Channel3.terminal column3 CoarseProfileReplay.Width1932Score364Channel3.checked CoarseProfileReplay.Width1932Score500Channel3.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel3.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel3.txt"

private def column4 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel4.at438
private theorem checked4 :
    segment (parameters 1932 (fun _ _ => 2^53)) 4 0 (initial 1932 4) 438 = some column4 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel4.spec 4 364 74 (initial 1932 4) CoarseProfileReplay.Width1932Score364Channel4.terminal column4 CoarseProfileReplay.Width1932Score364Channel4.checked CoarseProfileReplay.Width1932Score500Channel4.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel4.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel4.txt"

private def column5 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel5.at438
private theorem checked5 :
    segment (parameters 1932 (fun _ _ => 2^53)) 5 0 (initial 1932 5) 438 = some column5 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel5.spec 5 364 74 (initial 1932 5) CoarseProfileReplay.Width1932Score364Channel5.terminal column5 CoarseProfileReplay.Width1932Score364Channel5.checked CoarseProfileReplay.Width1932Score500Channel5.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel5.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel5.txt"

private def column6 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel6.at438
private theorem checked6 :
    segment (parameters 1932 (fun _ _ => 2^53)) 6 0 (initial 1932 6) 438 = some column6 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel6.spec 6 364 74 (initial 1932 6) CoarseProfileReplay.Width1932Score364Channel6.terminal column6 CoarseProfileReplay.Width1932Score364Channel6.checked CoarseProfileReplay.Width1932Score500Channel6.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel6.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel6.txt"

private def column7 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel7.at438
private theorem checked7 :
    segment (parameters 1932 (fun _ _ => 2^53)) 7 0 (initial 1932 7) 438 = some column7 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel7.spec 7 364 74 (initial 1932 7) CoarseProfileReplay.Width1932Score364Channel7.terminal column7 CoarseProfileReplay.Width1932Score364Channel7.checked CoarseProfileReplay.Width1932Score500Channel7.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel7.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel7.txt"

private def column8 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel8.at438
private theorem checked8 :
    segment (parameters 1932 (fun _ _ => 2^53)) 8 0 (initial 1932 8) 438 = some column8 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel8.spec 8 364 74 (initial 1932 8) CoarseProfileReplay.Width1932Score364Channel8.terminal column8 CoarseProfileReplay.Width1932Score364Channel8.checked CoarseProfileReplay.Width1932Score500Channel8.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel8.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel8.txt"

private def column9 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel9.at438
private theorem checked9 :
    segment (parameters 1932 (fun _ _ => 2^53)) 9 0 (initial 1932 9) 438 = some column9 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel9.spec 9 364 74 (initial 1932 9) CoarseProfileReplay.Width1932Score364Channel9.terminal column9 CoarseProfileReplay.Width1932Score364Channel9.checked CoarseProfileReplay.Width1932Score500Channel9.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel9.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel9.txt"

private def column10 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel10.at438
private theorem checked10 :
    segment (parameters 1932 (fun _ _ => 2^53)) 10 0 (initial 1932 10) 438 = some column10 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel10.spec 10 364 74 (initial 1932 10) CoarseProfileReplay.Width1932Score364Channel10.terminal column10 CoarseProfileReplay.Width1932Score364Channel10.checked CoarseProfileReplay.Width1932Score500Channel10.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel10.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel10.txt"

private def column11 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel11.at438
private theorem checked11 :
    segment (parameters 1932 (fun _ _ => 2^53)) 11 0 (initial 1932 11) 438 = some column11 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel11.spec 11 364 74 (initial 1932 11) CoarseProfileReplay.Width1932Score364Channel11.terminal column11 CoarseProfileReplay.Width1932Score364Channel11.checked CoarseProfileReplay.Width1932Score500Channel11.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel11.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel11.txt"

private def column12 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel12.at438
private theorem checked12 :
    segment (parameters 1932 (fun _ _ => 2^53)) 12 0 (initial 1932 12) 438 = some column12 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel12.spec 12 364 74 (initial 1932 12) CoarseProfileReplay.Width1932Score364Channel12.terminal column12 CoarseProfileReplay.Width1932Score364Channel12.checked CoarseProfileReplay.Width1932Score500Channel12.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel12.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel12.txt"

private def column13 : Words := coarseProfileWords% CoarseProfileReplay.Width1932Score500Channel13.at438
private theorem checked13 :
    segment (parameters 1932 (fun _ _ => 2^53)) 13 0 (initial 1932 13) 438 = some column13 :=
  @append_checked CoarseProfileReplay.Width1932Score500Channel13.spec 13 364 74 (initial 1932 13) CoarseProfileReplay.Width1932Score364Channel13.terminal column13 CoarseProfileReplay.Width1932Score364Channel13.checked CoarseProfileReplay.Width1932Score500Channel13.at438

exportCoarseProfile% CoarseProfileReplay.Width1932Score500Channel13.at438 1932 "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Cutoff438Channel13.txt"

def profile (s j : ℕ) : ℕ :=
  match s with
  | 3 => column1.cell 1932 true j
  | 4 => column2.cell 1932 true j
  | 5 => column3.cell 1932 true j
  | 6 => column4.cell 1932 true j
  | 7 => column5.cell 1932 true j
  | 8 => column6.cell 1932 true j
  | 9 => column7.cell 1932 true j
  | 10 => column8.cell 1932 true j
  | 11 => column9.cell 1932 true j
  | 12 => column10.cell 1932 true j
  | 13 => column11.cell 1932 true j
  | 14 => column12.cell 1932 true j
  | 15 => column13.cell 1932 true j
  | _ => 0

theorem bound (theta : Theta4) {s j : ℕ} (low : 3 ≤ s) (high : s ≤ 15) (fit : j < 1932) :
    support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule ScoredSieve.noClip 438) true j ≤
      val (profile s j) := by
  interval_cases s
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=3) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked1 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=4) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked2 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=5) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked3 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=6) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked4 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=7) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked5 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=8) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked6 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=9) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked7 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=10) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked8 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=11) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked9 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=12) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked10 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=13) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked11 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=14) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked12 fit
  · exact ordinary_support_of_run rh theta (levels:=1932) (z:=438)
      (j:=j) (s:=15) (fun _ _ => 2^53)
      (by decide) (by decide) (by decide) (by decide) checked13 fit

#print axioms bound

end CoarseProfileReplay.Width1932Cutoff438
