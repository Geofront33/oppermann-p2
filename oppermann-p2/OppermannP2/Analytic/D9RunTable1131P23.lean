import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 390 4=true := by decide +kernel

private theorem checked0 : checkRuns 390 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 390 4=823393637 := by decide +kernel

private theorem valid0 : checkRuns 390 4=true := checked0

private theorem paid0 : (∑ i∈Ico 390 394,runSpatial i)=823393637 :=
  @append_run_cost 390 390 4 0 823393637 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 394 4=true := by decide +kernel

private theorem checked4 : checkRuns 394 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 394 4=772059337 := by decide +kernel

private theorem valid4 : checkRuns 390 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 390 398,runSpatial i)=1595452974 :=
  @append_run_cost 390 394 4 823393637 772059337 (by decide) paid0 word4

private theorem fast8 : fastRuns 398 4=true := by decide +kernel

private theorem checked8 : checkRuns 398 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 398 4=749750792 := by decide +kernel

private theorem valid8 : checkRuns 390 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 390 402,runSpatial i)=2345203766 :=
  @append_run_cost 390 398 4 1595452974 749750792 (by decide) paid4 word8

theorem checked_run_part23 : checkRuns 390 12=true := valid8

theorem paid_run_part23 : (∑ i∈Ico 390 402,runSpatial i)=2345203766 := paid8

#print axioms checked_run_part23
#print axioms paid_run_part23

end OppermannP2.D9Terminal.H1131
