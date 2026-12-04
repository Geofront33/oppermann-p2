import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 163 4=true := by decide +kernel

private theorem checked0 : checkRuns 163 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 163 4=126567841 := by decide +kernel

private theorem valid0 : checkRuns 163 4=true := checked0

private theorem paid0 : (∑ i∈Ico 163 167,runSpatial i)=126567841 :=
  @append_run_cost 163 163 4 0 126567841 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 167 4=true := by decide +kernel

private theorem checked4 : checkRuns 167 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 167 4=126655597 := by decide +kernel

private theorem valid4 : checkRuns 163 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 163 171,runSpatial i)=253223438 :=
  @append_run_cost 163 167 4 126567841 126655597 (by decide) paid0 word4

private theorem fast8 : fastRuns 171 4=true := by decide +kernel

private theorem checked8 : checkRuns 171 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 171 4=131295410 := by decide +kernel

private theorem valid8 : checkRuns 163 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 163 175,runSpatial i)=384518848 :=
  @append_run_cost 163 171 4 253223438 131295410 (by decide) paid4 word8

theorem checked_run_part4 : checkRuns 163 12=true := valid8

theorem paid_run_part4 : (∑ i∈Ico 163 175,runSpatial i)=384518848 := paid8

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H1144
