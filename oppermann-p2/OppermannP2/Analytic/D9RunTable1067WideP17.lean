import OppermannP2.Analytic.D9RunTableFast1067Wide

namespace OppermannP2.D9Terminal.H1067Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 501 4=true := by decide +kernel

private theorem checked0 : checkRuns 501 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 501 4=4945336338 := by decide +kernel

private theorem valid0 : checkRuns 501 4=true := checked0

private theorem paid0 : (∑ i∈Ico 501 505,runSpatial i)=4945336338 :=
  @append_run_cost 501 501 4 0 4945336338 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 505 1=true := by decide +kernel

private theorem checked4 : checkRuns 505 1=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 505 1=860476864 := by decide +kernel

private theorem valid4 : checkRuns 501 5=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 501 506,runSpatial i)=5805813202 :=
  @append_run_cost 501 505 1 4945336338 860476864 (by decide) paid0 word4

theorem checked_run_part17 : checkRuns 501 5=true := valid4

theorem paid_run_part17 : (∑ i∈Ico 501 506,runSpatial i)=5805813202 := paid4

#print axioms checked_run_part17
#print axioms paid_run_part17

end OppermannP2.D9Terminal.H1067Wide
