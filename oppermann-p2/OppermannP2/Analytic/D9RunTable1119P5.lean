import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 173 4=true := by decide +kernel

private theorem checked0 : checkRuns 173 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 173 4=213375347 := by decide +kernel

private theorem valid0 : checkRuns 173 4=true := checked0

private theorem paid0 : (∑ i∈Ico 173 177,runSpatial i)=213375347 :=
  @append_run_cost 173 173 4 0 213375347 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 177 4=true := by decide +kernel

private theorem checked4 : checkRuns 177 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 177 4=270970574 := by decide +kernel

private theorem valid4 : checkRuns 173 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 173 181,runSpatial i)=484345921 :=
  @append_run_cost 173 177 4 213375347 270970574 (by decide) paid0 word4

private theorem fast8 : fastRuns 181 4=true := by decide +kernel

private theorem checked8 : checkRuns 181 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 181 4=300712334 := by decide +kernel

private theorem valid8 : checkRuns 173 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 173 185,runSpatial i)=785058255 :=
  @append_run_cost 173 181 4 484345921 300712334 (by decide) paid4 word8

theorem checked_run_part5 : checkRuns 173 12=true := valid8

theorem paid_run_part5 : (∑ i∈Ico 173 185,runSpatial i)=785058255 := paid8

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H1119
