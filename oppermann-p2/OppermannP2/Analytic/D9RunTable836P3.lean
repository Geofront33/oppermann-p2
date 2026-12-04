import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 156 4=true := by decide +kernel

private theorem checked0 : checkRuns 156 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 156 4=390072861 := by decide +kernel

private theorem valid0 : checkRuns 156 4=true := checked0

private theorem paid0 : (∑ i∈Ico 156 160,runSpatial i)=390072861 :=
  @append_run_cost 156 156 4 0 390072861 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 160 4=true := by decide +kernel

private theorem checked4 : checkRuns 160 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 160 4=449974047 := by decide +kernel

private theorem valid4 : checkRuns 156 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 156 164,runSpatial i)=840046908 :=
  @append_run_cost 156 160 4 390072861 449974047 (by decide) paid0 word4

private theorem fast8 : fastRuns 164 4=true := by decide +kernel

private theorem checked8 : checkRuns 164 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 164 4=459063555 := by decide +kernel

private theorem valid8 : checkRuns 156 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 156 168,runSpatial i)=1299110463 :=
  @append_run_cost 156 164 4 840046908 459063555 (by decide) paid4 word8

private theorem fast12 : fastRuns 168 4=true := by decide +kernel

private theorem checked12 : checkRuns 168 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 168 4=525752231 := by decide +kernel

private theorem valid12 : checkRuns 156 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 156 172,runSpatial i)=1824862694 :=
  @append_run_cost 156 168 4 1299110463 525752231 (by decide) paid8 word12

private theorem fast16 : fastRuns 172 4=true := by decide +kernel

private theorem checked16 : checkRuns 172 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 172 4=542816873 := by decide +kernel

private theorem valid16 : checkRuns 156 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 156 176,runSpatial i)=2367679567 :=
  @append_run_cost 156 172 4 1824862694 542816873 (by decide) paid12 word16

private theorem fast20 : fastRuns 176 4=true := by decide +kernel

private theorem checked20 : checkRuns 176 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 176 4=558415500 := by decide +kernel

private theorem valid20 : checkRuns 156 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 156 180,runSpatial i)=2926095067 :=
  @append_run_cost 156 176 4 2367679567 558415500 (by decide) paid16 word20

theorem checked_run_part3 : checkRuns 156 24=true := valid20

theorem paid_run_part3 : (∑ i∈Ico 156 180,runSpatial i)=2926095067 := paid20

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H836
