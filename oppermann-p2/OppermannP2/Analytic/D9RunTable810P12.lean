import OppermannP2.Analytic.D9RunTableFast810

namespace OppermannP2.D9Terminal.H810

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 371 4=true := by decide +kernel

private theorem checked0 : checkRuns 371 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 371 4=6074861996 := by decide +kernel

private theorem valid0 : checkRuns 371 4=true := checked0

private theorem paid0 : (∑ i∈Ico 371 375,runSpatial i)=6074861996 :=
  @append_run_cost 371 371 4 0 6074861996 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 375 4=true := by decide +kernel

private theorem checked4 : checkRuns 375 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 375 4=7096895350 := by decide +kernel

private theorem valid4 : checkRuns 371 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 371 379,runSpatial i)=13171757346 :=
  @append_run_cost 371 375 4 6074861996 7096895350 (by decide) paid0 word4

theorem checked_run_part12 : checkRuns 371 8=true := valid4

theorem paid_run_part12 : (∑ i∈Ico 371 379,runSpatial i)=13171757346 := paid4

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H810
