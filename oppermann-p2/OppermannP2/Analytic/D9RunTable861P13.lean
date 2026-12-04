import OppermannP2.Analytic.D9RunTableFast861

namespace OppermannP2.D9Terminal.H861

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 397 4=true := by decide +kernel

private theorem checked0 : checkRuns 397 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 397 4=6682498302 := by decide +kernel

private theorem valid0 : checkRuns 397 4=true := checked0

private theorem paid0 : (∑ i∈Ico 397 401,runSpatial i)=6682498302 :=
  @append_run_cost 397 397 4 0 6682498302 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 401 2=true := by decide +kernel

private theorem checked4 : checkRuns 401 2=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 401 2=3162177327 := by decide +kernel

private theorem valid4 : checkRuns 397 6=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 397 403,runSpatial i)=9844675629 :=
  @append_run_cost 397 401 2 6682498302 3162177327 (by decide) paid0 word4

theorem checked_run_part13 : checkRuns 397 6=true := valid4

theorem paid_run_part13 : (∑ i∈Ico 397 403,runSpatial i)=9844675629 := paid4

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H861
