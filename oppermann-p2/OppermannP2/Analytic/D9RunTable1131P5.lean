import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 174 4=true := by decide +kernel

private theorem checked0 : checkRuns 174 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 174 4=198366986 := by decide +kernel

private theorem valid0 : checkRuns 174 4=true := checked0

private theorem paid0 : (∑ i∈Ico 174 178,runSpatial i)=198366986 :=
  @append_run_cost 174 174 4 0 198366986 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 178 4=true := by decide +kernel

private theorem checked4 : checkRuns 178 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 178 4=247480882 := by decide +kernel

private theorem valid4 : checkRuns 174 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 174 182,runSpatial i)=445847868 :=
  @append_run_cost 174 178 4 198366986 247480882 (by decide) paid0 word4

private theorem fast8 : fastRuns 182 4=true := by decide +kernel

private theorem checked8 : checkRuns 182 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 182 4=264517592 := by decide +kernel

private theorem valid8 : checkRuns 174 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 174 186,runSpatial i)=710365460 :=
  @append_run_cost 174 182 4 445847868 264517592 (by decide) paid4 word8

theorem checked_run_part5 : checkRuns 174 12=true := valid8

theorem paid_run_part5 : (∑ i∈Ico 174 186,runSpatial i)=710365460 := paid8

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H1131
