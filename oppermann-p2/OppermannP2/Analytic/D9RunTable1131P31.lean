import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 486 4=true := by decide +kernel

private theorem checked0 : checkRuns 486 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 486 4=1172600262 := by decide +kernel

private theorem valid0 : checkRuns 486 4=true := checked0

private theorem paid0 : (∑ i∈Ico 486 490,runSpatial i)=1172600262 :=
  @append_run_cost 486 486 4 0 1172600262 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 490 4=true := by decide +kernel

private theorem checked4 : checkRuns 490 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 490 4=1158810117 := by decide +kernel

private theorem valid4 : checkRuns 486 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 486 494,runSpatial i)=2331410379 :=
  @append_run_cost 486 490 4 1172600262 1158810117 (by decide) paid0 word4

private theorem fast8 : fastRuns 494 4=true := by decide +kernel

private theorem checked8 : checkRuns 494 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 494 4=1611779209 := by decide +kernel

private theorem valid8 : checkRuns 486 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 486 498,runSpatial i)=3943189588 :=
  @append_run_cost 486 494 4 2331410379 1611779209 (by decide) paid4 word8

theorem checked_run_part31 : checkRuns 486 12=true := valid8

theorem paid_run_part31 : (∑ i∈Ico 486 498,runSpatial i)=3943189588 := paid8

#print axioms checked_run_part31
#print axioms paid_run_part31

end OppermannP2.D9Terminal.H1131
