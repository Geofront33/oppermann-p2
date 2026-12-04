import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 139 4=true := by decide +kernel

private theorem checked0 : checkRuns 139 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 139 4=130970140 := by decide +kernel

private theorem valid0 : checkRuns 139 4=true := checked0

private theorem paid0 : (∑ i∈Ico 139 143,runSpatial i)=130970140 :=
  @append_run_cost 139 139 4 0 130970140 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 143 4=true := by decide +kernel

private theorem checked4 : checkRuns 143 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 143 4=130127441 := by decide +kernel

private theorem valid4 : checkRuns 139 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 139 147,runSpatial i)=261097581 :=
  @append_run_cost 139 143 4 130970140 130127441 (by decide) paid0 word4

private theorem fast8 : fastRuns 147 4=true := by decide +kernel

private theorem checked8 : checkRuns 147 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 147 4=129323789 := by decide +kernel

private theorem valid8 : checkRuns 139 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 139 151,runSpatial i)=390421370 :=
  @append_run_cost 139 147 4 261097581 129323789 (by decide) paid4 word8

theorem checked_run_part2 : checkRuns 139 12=true := valid8

theorem paid_run_part2 : (∑ i∈Ico 139 151,runSpatial i)=390421370 := paid8

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H1144
