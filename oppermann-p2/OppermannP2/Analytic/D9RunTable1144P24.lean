import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 403 4=true := by decide +kernel

private theorem checked0 : checkRuns 403 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 403 4=733946200 := by decide +kernel

private theorem valid0 : checkRuns 403 4=true := checked0

private theorem paid0 : (∑ i∈Ico 403 407,runSpatial i)=733946200 :=
  @append_run_cost 403 403 4 0 733946200 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 407 4=true := by decide +kernel

private theorem checked4 : checkRuns 407 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 407 4=706929842 := by decide +kernel

private theorem valid4 : checkRuns 403 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 403 411,runSpatial i)=1440876042 :=
  @append_run_cost 403 407 4 733946200 706929842 (by decide) paid0 word4

private theorem fast8 : fastRuns 411 4=true := by decide +kernel

private theorem checked8 : checkRuns 411 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 411 4=768222295 := by decide +kernel

private theorem valid8 : checkRuns 403 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 403 415,runSpatial i)=2209098337 :=
  @append_run_cost 403 411 4 1440876042 768222295 (by decide) paid4 word8

theorem checked_run_part24 : checkRuns 403 12=true := valid8

theorem paid_run_part24 : (∑ i∈Ico 403 415,runSpatial i)=2209098337 := paid8

#print axioms checked_run_part24
#print axioms paid_run_part24

end OppermannP2.D9Terminal.H1144
