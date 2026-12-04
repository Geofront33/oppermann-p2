import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 342 4=true := by decide +kernel

private theorem checked0 : checkRuns 342 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 342 4=875946055 := by decide +kernel

private theorem valid0 : checkRuns 342 4=true := checked0

private theorem paid0 : (∑ i∈Ico 342 346,runSpatial i)=875946055 :=
  @append_run_cost 342 342 4 0 875946055 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 346 4=true := by decide +kernel

private theorem checked4 : checkRuns 346 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 346 4=864441913 := by decide +kernel

private theorem valid4 : checkRuns 342 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 342 350,runSpatial i)=1740387968 :=
  @append_run_cost 342 346 4 875946055 864441913 (by decide) paid0 word4

private theorem fast8 : fastRuns 350 4=true := by decide +kernel

private theorem checked8 : checkRuns 350 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 350 4=814513878 := by decide +kernel

private theorem valid8 : checkRuns 342 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 342 354,runSpatial i)=2554901846 :=
  @append_run_cost 342 350 4 1740387968 814513878 (by decide) paid4 word8

theorem checked_run_part19 : checkRuns 342 12=true := valid8

theorem paid_run_part19 : (∑ i∈Ico 342 354,runSpatial i)=2554901846 := paid8

#print axioms checked_run_part19
#print axioms paid_run_part19

end OppermannP2.D9Terminal.H1131
