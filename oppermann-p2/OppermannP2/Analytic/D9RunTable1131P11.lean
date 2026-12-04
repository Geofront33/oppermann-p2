import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 246 4=true := by decide +kernel

private theorem checked0 : checkRuns 246 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 246 4=740097460 := by decide +kernel

private theorem valid0 : checkRuns 246 4=true := checked0

private theorem paid0 : (∑ i∈Ico 246 250,runSpatial i)=740097460 :=
  @append_run_cost 246 246 4 0 740097460 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 250 4=true := by decide +kernel

private theorem checked4 : checkRuns 250 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 250 4=753475263 := by decide +kernel

private theorem valid4 : checkRuns 246 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 246 254,runSpatial i)=1493572723 :=
  @append_run_cost 246 250 4 740097460 753475263 (by decide) paid0 word4

private theorem fast8 : fastRuns 254 4=true := by decide +kernel

private theorem checked8 : checkRuns 254 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 254 4=774836706 := by decide +kernel

private theorem valid8 : checkRuns 246 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 246 258,runSpatial i)=2268409429 :=
  @append_run_cost 246 254 4 1493572723 774836706 (by decide) paid4 word8

theorem checked_run_part11 : checkRuns 246 12=true := valid8

theorem paid_run_part11 : (∑ i∈Ico 246 258,runSpatial i)=2268409429 := paid8

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H1131
