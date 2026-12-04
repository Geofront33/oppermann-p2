import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 162 4=true := by decide +kernel

private theorem checked0 : checkRuns 162 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 162 4=152874879 := by decide +kernel

private theorem valid0 : checkRuns 162 4=true := checked0

private theorem paid0 : (∑ i∈Ico 162 166,runSpatial i)=152874879 :=
  @append_run_cost 162 162 4 0 152874879 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 166 4=true := by decide +kernel

private theorem checked4 : checkRuns 166 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 166 4=179115090 := by decide +kernel

private theorem valid4 : checkRuns 162 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 162 170,runSpatial i)=331989969 :=
  @append_run_cost 162 166 4 152874879 179115090 (by decide) paid0 word4

private theorem fast8 : fastRuns 170 4=true := by decide +kernel

private theorem checked8 : checkRuns 170 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 170 4=135765501 := by decide +kernel

private theorem valid8 : checkRuns 162 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 162 174,runSpatial i)=467755470 :=
  @append_run_cost 162 170 4 331989969 135765501 (by decide) paid4 word8

theorem checked_run_part4 : checkRuns 162 12=true := valid8

theorem paid_run_part4 : (∑ i∈Ico 162 174,runSpatial i)=467755470 := paid8

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H1131
