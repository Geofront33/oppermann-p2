import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 269 4=true := by decide +kernel

private theorem checked0 : checkRuns 269 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 269 4=1066702115 := by decide +kernel

private theorem valid0 : checkRuns 269 4=true := checked0

private theorem paid0 : (∑ i∈Ico 269 273,runSpatial i)=1066702115 :=
  @append_run_cost 269 269 4 0 1066702115 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 273 4=true := by decide +kernel

private theorem checked4 : checkRuns 273 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 273 4=1080363011 := by decide +kernel

private theorem valid4 : checkRuns 269 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 269 277,runSpatial i)=2147065126 :=
  @append_run_cost 269 273 4 1066702115 1080363011 (by decide) paid0 word4

private theorem fast8 : fastRuns 277 4=true := by decide +kernel

private theorem checked8 : checkRuns 277 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 277 4=1204200876 := by decide +kernel

private theorem valid8 : checkRuns 269 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 269 281,runSpatial i)=3351266002 :=
  @append_run_cost 269 277 4 2147065126 1204200876 (by decide) paid4 word8

theorem checked_run_part13 : checkRuns 269 12=true := valid8

theorem paid_run_part13 : (∑ i∈Ico 269 281,runSpatial i)=3351266002 := paid8

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H1119
