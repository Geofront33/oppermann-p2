import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 114 4=true := by decide +kernel

private theorem checked0 : checkRuns 114 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 114 4=117646524 := by decide +kernel

private theorem valid0 : checkRuns 114 4=true := checked0

private theorem paid0 : (∑ i∈Ico 114 118,runSpatial i)=117646524 :=
  @append_run_cost 114 114 4 0 117646524 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 118 4=true := by decide +kernel

private theorem checked4 : checkRuns 118 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 118 4=136411232 := by decide +kernel

private theorem valid4 : checkRuns 114 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 114 122,runSpatial i)=254057756 :=
  @append_run_cost 114 118 4 117646524 136411232 (by decide) paid0 word4

private theorem fast8 : fastRuns 122 4=true := by decide +kernel

private theorem checked8 : checkRuns 122 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 122 4=135295602 := by decide +kernel

private theorem valid8 : checkRuns 114 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 114 126,runSpatial i)=389353358 :=
  @append_run_cost 114 122 4 254057756 135295602 (by decide) paid4 word8

theorem checked_run_part0 : checkRuns 114 12=true := valid8

theorem paid_run_part0 : (∑ i∈Ico 114 126,runSpatial i)=389353358 := paid8

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H1131
