import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 343 4=true := by decide +kernel

private theorem checked0 : checkRuns 343 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 343 4=784681456 := by decide +kernel

private theorem valid0 : checkRuns 343 4=true := checked0

private theorem paid0 : (∑ i∈Ico 343 347,runSpatial i)=784681456 :=
  @append_run_cost 343 343 4 0 784681456 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 347 4=true := by decide +kernel

private theorem checked4 : checkRuns 347 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 347 4=886982857 := by decide +kernel

private theorem valid4 : checkRuns 343 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 343 351,runSpatial i)=1671664313 :=
  @append_run_cost 343 347 4 784681456 886982857 (by decide) paid0 word4

private theorem fast8 : fastRuns 351 4=true := by decide +kernel

private theorem checked8 : checkRuns 351 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 351 4=844624872 := by decide +kernel

private theorem valid8 : checkRuns 343 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 343 355,runSpatial i)=2516289185 :=
  @append_run_cost 343 351 4 1671664313 844624872 (by decide) paid4 word8

theorem checked_run_part19 : checkRuns 343 12=true := valid8

theorem paid_run_part19 : (∑ i∈Ico 343 355,runSpatial i)=2516289185 := paid8

#print axioms checked_run_part19
#print axioms paid_run_part19

end OppermannP2.D9Terminal.H1144
