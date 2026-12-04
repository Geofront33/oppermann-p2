import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 510 4=true := by decide +kernel

private theorem checked0 : checkRuns 510 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 510 4=2010952837 := by decide +kernel

private theorem valid0 : checkRuns 510 4=true := checked0

private theorem paid0 : (∑ i∈Ico 510 514,runSpatial i)=2010952837 :=
  @append_run_cost 510 510 4 0 2010952837 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 514 4=true := by decide +kernel

private theorem checked4 : checkRuns 514 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 514 4=2146167354 := by decide +kernel

private theorem valid4 : checkRuns 510 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 510 518,runSpatial i)=4157120191 :=
  @append_run_cost 510 514 4 2010952837 2146167354 (by decide) paid0 word4

private theorem fast8 : fastRuns 518 4=true := by decide +kernel

private theorem checked8 : checkRuns 518 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 518 4=2126613332 := by decide +kernel

private theorem valid8 : checkRuns 510 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 510 522,runSpatial i)=6283733523 :=
  @append_run_cost 510 518 4 4157120191 2126613332 (by decide) paid4 word8

theorem checked_run_part33 : checkRuns 510 12=true := valid8

theorem paid_run_part33 : (∑ i∈Ico 510 522,runSpatial i)=6283733523 := paid8

#print axioms checked_run_part33
#print axioms paid_run_part33

end OppermannP2.D9Terminal.H1131
