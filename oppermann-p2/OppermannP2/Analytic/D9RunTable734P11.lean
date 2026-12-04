import OppermannP2.Analytic.D9RunTableFast734

namespace OppermannP2.D9Terminal.H734

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 334 4=true := by decide +kernel

private theorem checked0 : checkRuns 334 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 334 4=6949573373 := by decide +kernel

private theorem valid0 : checkRuns 334 4=true := checked0

private theorem paid0 : (∑ i∈Ico 334 338,runSpatial i)=6949573373 :=
  @append_run_cost 334 334 4 0 6949573373 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 338 3=true := by decide +kernel

private theorem checked4 : checkRuns 338 3=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 338 3=5101948198 := by decide +kernel

private theorem valid4 : checkRuns 334 7=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 334 341,runSpatial i)=12051521571 :=
  @append_run_cost 334 338 3 6949573373 5101948198 (by decide) paid0 word4

theorem checked_run_part11 : checkRuns 334 7=true := valid4

theorem paid_run_part11 : (∑ i∈Ico 334 341,runSpatial i)=12051521571 := paid4

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H734
