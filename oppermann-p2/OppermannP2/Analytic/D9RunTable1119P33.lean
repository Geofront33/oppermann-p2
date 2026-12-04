import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 509 4=true := by decide +kernel

private theorem checked0 : checkRuns 509 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 509 4=2149748116 := by decide +kernel

private theorem valid0 : checkRuns 509 4=true := checked0

private theorem paid0 : (∑ i∈Ico 509 513,runSpatial i)=2149748116 :=
  @append_run_cost 509 509 4 0 2149748116 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 513 4=true := by decide +kernel

private theorem checked4 : checkRuns 513 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 513 4=2131739443 := by decide +kernel

private theorem valid4 : checkRuns 509 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 509 517,runSpatial i)=4281487559 :=
  @append_run_cost 509 513 4 2149748116 2131739443 (by decide) paid0 word4

private theorem fast8 : fastRuns 517 4=true := by decide +kernel

private theorem checked8 : checkRuns 517 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 517 4=2764504142 := by decide +kernel

private theorem valid8 : checkRuns 509 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 509 521,runSpatial i)=7045991701 :=
  @append_run_cost 509 517 4 4281487559 2764504142 (by decide) paid4 word8

theorem checked_run_part33 : checkRuns 509 12=true := valid8

theorem paid_run_part33 : (∑ i∈Ico 509 521,runSpatial i)=7045991701 := paid8

#print axioms checked_run_part33
#print axioms paid_run_part33

end OppermannP2.D9Terminal.H1119
