import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 293 4=true := by decide +kernel

private theorem checked0 : checkRuns 293 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 293 4=1188984151 := by decide +kernel

private theorem valid0 : checkRuns 293 4=true := checked0

private theorem paid0 : (∑ i∈Ico 293 297,runSpatial i)=1188984151 :=
  @append_run_cost 293 293 4 0 1188984151 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 297 4=true := by decide +kernel

private theorem checked4 : checkRuns 297 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 297 4=1180181189 := by decide +kernel

private theorem valid4 : checkRuns 293 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 293 301,runSpatial i)=2369165340 :=
  @append_run_cost 293 297 4 1188984151 1180181189 (by decide) paid0 word4

private theorem fast8 : fastRuns 301 4=true := by decide +kernel

private theorem checked8 : checkRuns 301 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 301 4=1046350664 := by decide +kernel

private theorem valid8 : checkRuns 293 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 293 305,runSpatial i)=3415516004 :=
  @append_run_cost 293 301 4 2369165340 1046350664 (by decide) paid4 word8

theorem checked_run_part15 : checkRuns 293 12=true := valid8

theorem paid_run_part15 : (∑ i∈Ico 293 305,runSpatial i)=3415516004 := paid8

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H1119
