import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 414 4=true := by decide +kernel

private theorem checked0 : checkRuns 414 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 414 4=716924798 := by decide +kernel

private theorem valid0 : checkRuns 414 4=true := checked0

private theorem paid0 : (∑ i∈Ico 414 418,runSpatial i)=716924798 :=
  @append_run_cost 414 414 4 0 716924798 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 418 4=true := by decide +kernel

private theorem checked4 : checkRuns 418 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 418 4=675344991 := by decide +kernel

private theorem valid4 : checkRuns 414 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 414 422,runSpatial i)=1392269789 :=
  @append_run_cost 414 418 4 716924798 675344991 (by decide) paid0 word4

private theorem fast8 : fastRuns 422 4=true := by decide +kernel

private theorem checked8 : checkRuns 422 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 422 4=750091248 := by decide +kernel

private theorem valid8 : checkRuns 414 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 414 426,runSpatial i)=2142361037 :=
  @append_run_cost 414 422 4 1392269789 750091248 (by decide) paid4 word8

theorem checked_run_part25 : checkRuns 414 12=true := valid8

theorem paid_run_part25 : (∑ i∈Ico 414 426,runSpatial i)=2142361037 := paid8

#print axioms checked_run_part25
#print axioms paid_run_part25

end OppermannP2.D9Terminal.H1131
