import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 223 4=true := by decide +kernel

private theorem checked0 : checkRuns 223 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 223 4=472954168 := by decide +kernel

private theorem valid0 : checkRuns 223 4=true := checked0

private theorem paid0 : (∑ i∈Ico 223 227,runSpatial i)=472954168 :=
  @append_run_cost 223 223 4 0 472954168 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 227 4=true := by decide +kernel

private theorem checked4 : checkRuns 227 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 227 4=534003409 := by decide +kernel

private theorem valid4 : checkRuns 223 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 223 231,runSpatial i)=1006957577 :=
  @append_run_cost 223 227 4 472954168 534003409 (by decide) paid0 word4

private theorem fast8 : fastRuns 231 4=true := by decide +kernel

private theorem checked8 : checkRuns 231 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 231 4=549052386 := by decide +kernel

private theorem valid8 : checkRuns 223 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 223 235,runSpatial i)=1556009963 :=
  @append_run_cost 223 231 4 1006957577 549052386 (by decide) paid4 word8

theorem checked_run_part9 : checkRuns 223 12=true := valid8

theorem paid_run_part9 : (∑ i∈Ico 223 235,runSpatial i)=1556009963 := paid8

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H1144
