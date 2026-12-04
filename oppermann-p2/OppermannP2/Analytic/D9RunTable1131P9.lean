import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 222 4=true := by decide +kernel

private theorem checked0 : checkRuns 222 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 222 4=480203725 := by decide +kernel

private theorem valid0 : checkRuns 222 4=true := checked0

private theorem paid0 : (∑ i∈Ico 222 226,runSpatial i)=480203725 :=
  @append_run_cost 222 222 4 0 480203725 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 226 4=true := by decide +kernel

private theorem checked4 : checkRuns 226 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 226 4=542678768 := by decide +kernel

private theorem valid4 : checkRuns 222 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 222 230,runSpatial i)=1022882493 :=
  @append_run_cost 222 226 4 480203725 542678768 (by decide) paid0 word4

private theorem fast8 : fastRuns 230 4=true := by decide +kernel

private theorem checked8 : checkRuns 230 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 230 4=551728789 := by decide +kernel

private theorem valid8 : checkRuns 222 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 222 234,runSpatial i)=1574611282 :=
  @append_run_cost 222 230 4 1022882493 551728789 (by decide) paid4 word8

theorem checked_run_part9 : checkRuns 222 12=true := valid8

theorem paid_run_part9 : (∑ i∈Ico 222 234,runSpatial i)=1574611282 := paid8

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H1131
