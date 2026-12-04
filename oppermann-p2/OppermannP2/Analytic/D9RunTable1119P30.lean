import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 473 4=true := by decide +kernel

private theorem checked0 : checkRuns 473 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 473 4=1202560419 := by decide +kernel

private theorem valid0 : checkRuns 473 4=true := checked0

private theorem paid0 : (∑ i∈Ico 473 477,runSpatial i)=1202560419 :=
  @append_run_cost 473 473 4 0 1202560419 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 477 4=true := by decide +kernel

private theorem checked4 : checkRuns 477 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 477 4=1189937396 := by decide +kernel

private theorem valid4 : checkRuns 473 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 473 481,runSpatial i)=2392497815 :=
  @append_run_cost 473 477 4 1202560419 1189937396 (by decide) paid0 word4

private theorem fast8 : fastRuns 481 4=true := by decide +kernel

private theorem checked8 : checkRuns 481 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 481 4=1175346747 := by decide +kernel

private theorem valid8 : checkRuns 473 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 473 485,runSpatial i)=3567844562 :=
  @append_run_cost 473 481 4 2392497815 1175346747 (by decide) paid4 word8

theorem checked_run_part30 : checkRuns 473 12=true := valid8

theorem paid_run_part30 : (∑ i∈Ico 473 485,runSpatial i)=3567844562 := paid8

#print axioms checked_run_part30
#print axioms paid_run_part30

end OppermannP2.D9Terminal.H1119
