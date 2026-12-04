import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 365 4=true := by decide +kernel

private theorem checked0 : checkRuns 365 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 365 4=764828799 := by decide +kernel

private theorem valid0 : checkRuns 365 4=true := checked0

private theorem paid0 : (∑ i∈Ico 365 369,runSpatial i)=764828799 :=
  @append_run_cost 365 365 4 0 764828799 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 369 4=true := by decide +kernel

private theorem checked4 : checkRuns 369 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 369 4=855838296 := by decide +kernel

private theorem valid4 : checkRuns 365 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 365 373,runSpatial i)=1620667095 :=
  @append_run_cost 365 369 4 764828799 855838296 (by decide) paid0 word4

private theorem fast8 : fastRuns 373 4=true := by decide +kernel

private theorem checked8 : checkRuns 373 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 373 4=809120599 := by decide +kernel

private theorem valid8 : checkRuns 365 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 365 377,runSpatial i)=2429787694 :=
  @append_run_cost 365 373 4 1620667095 809120599 (by decide) paid4 word8

theorem checked_run_part21 : checkRuns 365 12=true := valid8

theorem paid_run_part21 : (∑ i∈Ico 365 377,runSpatial i)=2429787694 := paid8

#print axioms checked_run_part21
#print axioms paid_run_part21

end OppermannP2.D9Terminal.H1119
