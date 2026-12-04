import OppermannP2.Analytic.D9RunTableFast653

namespace OppermannP2.D9Terminal.H653

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 286 4=true := by decide +kernel

private theorem checked0 : checkRuns 286 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 286 4=4449162202 := by decide +kernel

private theorem valid0 : checkRuns 286 4=true := checked0

private theorem paid0 : (∑ i∈Ico 286 290,runSpatial i)=4449162202 :=
  @append_run_cost 286 286 4 0 4449162202 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 290 4=true := by decide +kernel

private theorem checked4 : checkRuns 290 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 290 4=5739665915 := by decide +kernel

private theorem valid4 : checkRuns 286 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 286 294,runSpatial i)=10188828117 :=
  @append_run_cost 286 290 4 4449162202 5739665915 (by decide) paid0 word4

private theorem fast8 : fastRuns 294 4=true := by decide +kernel

private theorem checked8 : checkRuns 294 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 294 4=6050736413 := by decide +kernel

private theorem valid8 : checkRuns 286 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 286 298,runSpatial i)=16239564530 :=
  @append_run_cost 286 294 4 10188828117 6050736413 (by decide) paid4 word8

private theorem fast12 : fastRuns 298 1=true := by decide +kernel

private theorem checked12 : checkRuns 298 1=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 298 1=1385817131 := by decide +kernel

private theorem valid12 : checkRuns 286 13=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 286 299,runSpatial i)=17625381661 :=
  @append_run_cost 286 298 1 16239564530 1385817131 (by decide) paid8 word12

theorem checked_run_part9 : checkRuns 286 13=true := valid12

theorem paid_run_part9 : (∑ i∈Ico 286 299,runSpatial i)=17625381661 := paid12

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H653
