import OppermannP2.Analytic.D9RunTableFast861

namespace OppermannP2.D9Terminal.H861

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 109 4=true := by decide +kernel

private theorem checked0 : checkRuns 109 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 109 4=273001180 := by decide +kernel

private theorem valid0 : checkRuns 109 4=true := checked0

private theorem paid0 : (∑ i∈Ico 109 113,runSpatial i)=273001180 :=
  @append_run_cost 109 109 4 0 273001180 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 113 4=true := by decide +kernel

private theorem checked4 : checkRuns 113 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 113 4=271204921 := by decide +kernel

private theorem valid4 : checkRuns 109 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 109 117,runSpatial i)=544206101 :=
  @append_run_cost 109 113 4 273001180 271204921 (by decide) paid0 word4

private theorem fast8 : fastRuns 117 4=true := by decide +kernel

private theorem checked8 : checkRuns 117 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 117 4=379188227 := by decide +kernel

private theorem valid8 : checkRuns 109 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 109 121,runSpatial i)=923394328 :=
  @append_run_cost 109 117 4 544206101 379188227 (by decide) paid4 word8

private theorem fast12 : fastRuns 121 4=true := by decide +kernel

private theorem checked12 : checkRuns 121 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 121 4=378830166 := by decide +kernel

private theorem valid12 : checkRuns 109 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 109 125,runSpatial i)=1302224494 :=
  @append_run_cost 109 121 4 923394328 378830166 (by decide) paid8 word12

private theorem fast16 : fastRuns 125 4=true := by decide +kernel

private theorem checked16 : checkRuns 125 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 125 4=338621998 := by decide +kernel

private theorem valid16 : checkRuns 109 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 109 129,runSpatial i)=1640846492 :=
  @append_run_cost 109 125 4 1302224494 338621998 (by decide) paid12 word16

private theorem fast20 : fastRuns 129 4=true := by decide +kernel

private theorem checked20 : checkRuns 129 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 129 4=334103644 := by decide +kernel

private theorem valid20 : checkRuns 109 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 109 133,runSpatial i)=1974950136 :=
  @append_run_cost 109 129 4 1640846492 334103644 (by decide) paid16 word20

theorem checked_run_part1 : checkRuns 109 24=true := valid20

theorem paid_run_part1 : (∑ i∈Ico 109 133,runSpatial i)=1974950136 := paid20

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H861
