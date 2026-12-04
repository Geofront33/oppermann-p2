import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 199 4=true := by decide +kernel

private theorem checked0 : checkRuns 199 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 199 4=348419443 := by decide +kernel

private theorem valid0 : checkRuns 199 4=true := checked0

private theorem paid0 : (∑ i∈Ico 199 203,runSpatial i)=348419443 :=
  @append_run_cost 199 199 4 0 348419443 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 203 4=true := by decide +kernel

private theorem checked4 : checkRuns 203 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 203 4=348512626 := by decide +kernel

private theorem valid4 : checkRuns 199 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 199 207,runSpatial i)=696932069 :=
  @append_run_cost 199 203 4 348419443 348512626 (by decide) paid0 word4

private theorem fast8 : fastRuns 207 4=true := by decide +kernel

private theorem checked8 : checkRuns 207 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 207 4=352612216 := by decide +kernel

private theorem valid8 : checkRuns 199 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 199 211,runSpatial i)=1049544285 :=
  @append_run_cost 199 207 4 696932069 352612216 (by decide) paid4 word8

theorem checked_run_part7 : checkRuns 199 12=true := valid8

theorem paid_run_part7 : (∑ i∈Ico 199 211,runSpatial i)=1049544285 := paid8

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H1144
