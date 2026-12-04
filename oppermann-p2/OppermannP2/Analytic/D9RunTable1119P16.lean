import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 305 4=true := by decide +kernel

private theorem checked0 : checkRuns 305 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 305 4=934682698 := by decide +kernel

private theorem valid0 : checkRuns 305 4=true := checked0

private theorem paid0 : (∑ i∈Ico 305 309,runSpatial i)=934682698 :=
  @append_run_cost 305 305 4 0 934682698 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 309 4=true := by decide +kernel

private theorem checked4 : checkRuns 309 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 309 4=914893020 := by decide +kernel

private theorem valid4 : checkRuns 305 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 305 313,runSpatial i)=1849575718 :=
  @append_run_cost 305 309 4 934682698 914893020 (by decide) paid0 word4

private theorem fast8 : fastRuns 313 4=true := by decide +kernel

private theorem checked8 : checkRuns 313 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 313 4=854100664 := by decide +kernel

private theorem valid8 : checkRuns 305 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 305 317,runSpatial i)=2703676382 :=
  @append_run_cost 305 313 4 1849575718 854100664 (by decide) paid4 word8

theorem checked_run_part16 : checkRuns 305 12=true := valid8

theorem paid_run_part16 : (∑ i∈Ico 305 317,runSpatial i)=2703676382 := paid8

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1119
