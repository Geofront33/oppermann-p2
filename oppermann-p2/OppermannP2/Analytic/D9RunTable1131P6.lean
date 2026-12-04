import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 186 4=true := by decide +kernel

private theorem checked0 : checkRuns 186 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 186 4=300849561 := by decide +kernel

private theorem valid0 : checkRuns 186 4=true := checked0

private theorem paid0 : (∑ i∈Ico 186 190,runSpatial i)=300849561 :=
  @append_run_cost 186 186 4 0 300849561 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 190 4=true := by decide +kernel

private theorem checked4 : checkRuns 190 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 190 4=338368273 := by decide +kernel

private theorem valid4 : checkRuns 186 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 186 194,runSpatial i)=639217834 :=
  @append_run_cost 186 190 4 300849561 338368273 (by decide) paid0 word4

private theorem fast8 : fastRuns 194 4=true := by decide +kernel

private theorem checked8 : checkRuns 194 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 194 4=345919100 := by decide +kernel

private theorem valid8 : checkRuns 186 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 186 198,runSpatial i)=985136934 :=
  @append_run_cost 186 194 4 639217834 345919100 (by decide) paid4 word8

theorem checked_run_part6 : checkRuns 186 12=true := valid8

theorem paid_run_part6 : (∑ i∈Ico 186 198,runSpatial i)=985136934 := paid8

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H1131
