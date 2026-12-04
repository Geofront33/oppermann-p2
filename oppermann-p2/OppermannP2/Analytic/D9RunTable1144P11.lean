import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 247 4=true := by decide +kernel

private theorem checked0 : checkRuns 247 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 247 4=656719994 := by decide +kernel

private theorem valid0 : checkRuns 247 4=true := checked0

private theorem paid0 : (∑ i∈Ico 247 251,runSpatial i)=656719994 :=
  @append_run_cost 247 247 4 0 656719994 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 251 4=true := by decide +kernel

private theorem checked4 : checkRuns 251 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 251 4=661214505 := by decide +kernel

private theorem valid4 : checkRuns 247 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 247 255,runSpatial i)=1317934499 :=
  @append_run_cost 247 251 4 656719994 661214505 (by decide) paid0 word4

private theorem fast8 : fastRuns 255 4=true := by decide +kernel

private theorem checked8 : checkRuns 255 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 255 4=758425085 := by decide +kernel

private theorem valid8 : checkRuns 247 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 247 259,runSpatial i)=2076359584 :=
  @append_run_cost 247 255 4 1317934499 758425085 (by decide) paid4 word8

theorem checked_run_part11 : checkRuns 247 12=true := valid8

theorem paid_run_part11 : (∑ i∈Ico 247 259,runSpatial i)=2076359584 := paid8

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H1144
