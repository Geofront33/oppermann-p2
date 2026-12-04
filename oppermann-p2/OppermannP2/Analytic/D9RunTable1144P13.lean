import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 271 4=true := by decide +kernel

private theorem checked0 : checkRuns 271 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 271 4=1027979324 := by decide +kernel

private theorem valid0 : checkRuns 271 4=true := checked0

private theorem paid0 : (∑ i∈Ico 271 275,runSpatial i)=1027979324 :=
  @append_run_cost 271 271 4 0 1027979324 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 275 4=true := by decide +kernel

private theorem checked4 : checkRuns 275 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 275 4=1048702654 := by decide +kernel

private theorem valid4 : checkRuns 271 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 271 279,runSpatial i)=2076681978 :=
  @append_run_cost 271 275 4 1027979324 1048702654 (by decide) paid0 word4

private theorem fast8 : fastRuns 279 4=true := by decide +kernel

private theorem checked8 : checkRuns 279 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 279 4=1067883794 := by decide +kernel

private theorem valid8 : checkRuns 271 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 271 283,runSpatial i)=3144565772 :=
  @append_run_cost 271 279 4 2076681978 1067883794 (by decide) paid4 word8

theorem checked_run_part13 : checkRuns 271 12=true := valid8

theorem paid_run_part13 : (∑ i∈Ico 271 283,runSpatial i)=3144565772 := paid8

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H1144
