import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 295 4=true := by decide +kernel

private theorem checked0 : checkRuns 295 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 295 4=1046708062 := by decide +kernel

private theorem valid0 : checkRuns 295 4=true := checked0

private theorem paid0 : (∑ i∈Ico 295 299,runSpatial i)=1046708062 :=
  @append_run_cost 295 295 4 0 1046708062 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 299 4=true := by decide +kernel

private theorem checked4 : checkRuns 299 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 299 4=1167688255 := by decide +kernel

private theorem valid4 : checkRuns 295 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 295 303,runSpatial i)=2214396317 :=
  @append_run_cost 295 299 4 1046708062 1167688255 (by decide) paid0 word4

private theorem fast8 : fastRuns 303 4=true := by decide +kernel

private theorem checked8 : checkRuns 303 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 303 4=1036491978 := by decide +kernel

private theorem valid8 : checkRuns 295 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 295 307,runSpatial i)=3250888295 :=
  @append_run_cost 295 303 4 2214396317 1036491978 (by decide) paid4 word8

theorem checked_run_part15 : checkRuns 295 12=true := valid8

theorem paid_run_part15 : (∑ i∈Ico 295 307,runSpatial i)=3250888295 := paid8

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H1144
