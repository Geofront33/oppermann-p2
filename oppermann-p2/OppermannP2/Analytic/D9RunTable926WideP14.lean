import OppermannP2.Analytic.D9RunTableFast926Wide

namespace OppermannP2.D9Terminal.H926Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 429 4=true := by decide +kernel

private theorem checked0 : checkRuns 429 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 429 4=9350364842 := by decide +kernel

private theorem valid0 : checkRuns 429 4=true := checked0

private theorem paid0 : (∑ i∈Ico 429 433,runSpatial i)=9350364842 :=
  @append_run_cost 429 429 4 0 9350364842 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 433 3=true := by decide +kernel

private theorem checked4 : checkRuns 433 3=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 433 3=7845155674 := by decide +kernel

private theorem valid4 : checkRuns 429 7=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 429 436,runSpatial i)=17195520516 :=
  @append_run_cost 429 433 3 9350364842 7845155674 (by decide) paid0 word4

theorem checked_run_part14 : checkRuns 429 7=true := valid4

theorem paid_run_part14 : (∑ i∈Ico 429 436,runSpatial i)=17195520516 := paid4

#print axioms checked_run_part14
#print axioms paid_run_part14

end OppermannP2.D9Terminal.H926Wide
