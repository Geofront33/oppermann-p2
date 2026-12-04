import OppermannP2.Analytic.D9RunTableFast761

namespace OppermannP2.D9Terminal.H761

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 347 4=true := by decide +kernel

private theorem checked0 : checkRuns 347 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 347 4=7550911775 := by decide +kernel

private theorem valid0 : checkRuns 347 4=true := checked0

private theorem paid0 : (∑ i∈Ico 347 351,runSpatial i)=7550911775 :=
  @append_run_cost 347 347 4 0 7550911775 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 351 1=true := by decide +kernel

private theorem checked4 : checkRuns 351 1=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 351 1=1811579274 := by decide +kernel

private theorem valid4 : checkRuns 347 5=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 347 352,runSpatial i)=9362491049 :=
  @append_run_cost 347 351 1 7550911775 1811579274 (by decide) paid0 word4

theorem checked_run_part11 : checkRuns 347 5=true := valid4

theorem paid_run_part11 : (∑ i∈Ico 347 352,runSpatial i)=9362491049 := paid4

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H761
