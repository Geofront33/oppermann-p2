import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 485 4=true := by decide +kernel

private theorem checked0 : checkRuns 485 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 485 4=1281277682 := by decide +kernel

private theorem valid0 : checkRuns 485 4=true := checked0

private theorem paid0 : (∑ i∈Ico 485 489,runSpatial i)=1281277682 :=
  @append_run_cost 485 485 4 0 1281277682 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 489 4=true := by decide +kernel

private theorem checked4 : checkRuns 489 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 489 4=1615461588 := by decide +kernel

private theorem valid4 : checkRuns 485 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 485 493,runSpatial i)=2896739270 :=
  @append_run_cost 485 489 4 1281277682 1615461588 (by decide) paid0 word4

private theorem fast8 : fastRuns 493 4=true := by decide +kernel

private theorem checked8 : checkRuns 493 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 493 4=1597092165 := by decide +kernel

private theorem valid8 : checkRuns 485 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 485 497,runSpatial i)=4493831435 :=
  @append_run_cost 485 493 4 2896739270 1597092165 (by decide) paid4 word8

theorem checked_run_part31 : checkRuns 485 12=true := valid8

theorem paid_run_part31 : (∑ i∈Ico 485 497,runSpatial i)=4493831435 := paid8

#print axioms checked_run_part31
#print axioms paid_run_part31

end OppermannP2.D9Terminal.H1119
