import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 209 4=true := by decide +kernel

private theorem checked0 : checkRuns 209 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 209 4=460858008 := by decide +kernel

private theorem valid0 : checkRuns 209 4=true := checked0

private theorem paid0 : (∑ i∈Ico 209 213,runSpatial i)=460858008 :=
  @append_run_cost 209 209 4 0 460858008 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 213 4=true := by decide +kernel

private theorem checked4 : checkRuns 213 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 213 4=467724143 := by decide +kernel

private theorem valid4 : checkRuns 209 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 209 217,runSpatial i)=928582151 :=
  @append_run_cost 209 213 4 460858008 467724143 (by decide) paid0 word4

private theorem fast8 : fastRuns 217 4=true := by decide +kernel

private theorem checked8 : checkRuns 217 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 217 4=481295908 := by decide +kernel

private theorem valid8 : checkRuns 209 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 209 221,runSpatial i)=1409878059 :=
  @append_run_cost 209 217 4 928582151 481295908 (by decide) paid4 word8

theorem checked_run_part8 : checkRuns 209 12=true := valid8

theorem paid_run_part8 : (∑ i∈Ico 209 221,runSpatial i)=1409878059 := paid8

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H1119
