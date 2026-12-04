import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 462 4=true := by decide +kernel

private theorem checked0 : checkRuns 462 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 462 4=900343819 := by decide +kernel

private theorem valid0 : checkRuns 462 4=true := checked0

private theorem paid0 : (∑ i∈Ico 462 466,runSpatial i)=900343819 :=
  @append_run_cost 462 462 4 0 900343819 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 466 4=true := by decide +kernel

private theorem checked4 : checkRuns 466 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 466 4=886595287 := by decide +kernel

private theorem valid4 : checkRuns 462 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 462 470,runSpatial i)=1786939106 :=
  @append_run_cost 462 466 4 900343819 886595287 (by decide) paid0 word4

private theorem fast8 : fastRuns 470 4=true := by decide +kernel

private theorem checked8 : checkRuns 470 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 470 4=962474806 := by decide +kernel

private theorem valid8 : checkRuns 462 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 462 474,runSpatial i)=2749413912 :=
  @append_run_cost 462 470 4 1786939106 962474806 (by decide) paid4 word8

theorem checked_run_part29 : checkRuns 462 12=true := valid8

theorem paid_run_part29 : (∑ i∈Ico 462 474,runSpatial i)=2749413912 := paid8

#print axioms checked_run_part29
#print axioms paid_run_part29

end OppermannP2.D9Terminal.H1131
