import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 235 4=true := by decide +kernel

private theorem checked0 : checkRuns 235 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 235 4=553722880 := by decide +kernel

private theorem valid0 : checkRuns 235 4=true := checked0

private theorem paid0 : (∑ i∈Ico 235 239,runSpatial i)=553722880 :=
  @append_run_cost 235 235 4 0 553722880 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 239 4=true := by decide +kernel

private theorem checked4 : checkRuns 239 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 239 4=627248909 := by decide +kernel

private theorem valid4 : checkRuns 235 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 235 243,runSpatial i)=1180971789 :=
  @append_run_cost 235 239 4 553722880 627248909 (by decide) paid0 word4

private theorem fast8 : fastRuns 243 4=true := by decide +kernel

private theorem checked8 : checkRuns 243 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 243 4=644407977 := by decide +kernel

private theorem valid8 : checkRuns 235 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 235 247,runSpatial i)=1825379766 :=
  @append_run_cost 235 243 4 1180971789 644407977 (by decide) paid4 word8

theorem checked_run_part10 : checkRuns 235 12=true := valid8

theorem paid_run_part10 : (∑ i∈Ico 235 247,runSpatial i)=1825379766 := paid8

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H1144
