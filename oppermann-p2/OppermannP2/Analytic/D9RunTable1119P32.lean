import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 497 4=true := by decide +kernel

private theorem checked0 : checkRuns 497 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 497 4=1585116404 := by decide +kernel

private theorem valid0 : checkRuns 497 4=true := checked0

private theorem paid0 : (∑ i∈Ico 497 501,runSpatial i)=1585116404 :=
  @append_run_cost 497 497 4 0 1585116404 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 501 4=true := by decide +kernel

private theorem checked4 : checkRuns 501 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 501 4=1568019434 := by decide +kernel

private theorem valid4 : checkRuns 497 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 497 505,runSpatial i)=3153135838 :=
  @append_run_cost 497 501 4 1585116404 1568019434 (by decide) paid0 word4

private theorem fast8 : fastRuns 505 4=true := by decide +kernel

private theorem checked8 : checkRuns 505 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 505 4=2176337759 := by decide +kernel

private theorem valid8 : checkRuns 497 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 497 509,runSpatial i)=5329473597 :=
  @append_run_cost 497 505 4 3153135838 2176337759 (by decide) paid4 word8

theorem checked_run_part32 : checkRuns 497 12=true := valid8

theorem paid_run_part32 : (∑ i∈Ico 497 509,runSpatial i)=5329473597 := paid8

#print axioms checked_run_part32
#print axioms paid_run_part32

end OppermannP2.D9Terminal.H1119
