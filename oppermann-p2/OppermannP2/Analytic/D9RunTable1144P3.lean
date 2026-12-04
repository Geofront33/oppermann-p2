import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 151 4=true := by decide +kernel

private theorem checked0 : checkRuns 151 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 151 4=128555756 := by decide +kernel

private theorem valid0 : checkRuns 151 4=true := checked0

private theorem paid0 : (∑ i∈Ico 151 155,runSpatial i)=128555756 :=
  @append_run_cost 151 151 4 0 128555756 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 155 4=true := by decide +kernel

private theorem checked4 : checkRuns 155 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 155 4=127823277 := by decide +kernel

private theorem valid4 : checkRuns 151 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 151 159,runSpatial i)=256379033 :=
  @append_run_cost 151 155 4 128555756 127823277 (by decide) paid0 word4

private theorem fast8 : fastRuns 159 4=true := by decide +kernel

private theorem checked8 : checkRuns 159 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 159 4=127132198 := by decide +kernel

private theorem valid8 : checkRuns 151 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 151 163,runSpatial i)=383511231 :=
  @append_run_cost 151 159 4 256379033 127132198 (by decide) paid4 word8

theorem checked_run_part3 : checkRuns 151 12=true := valid8

theorem paid_run_part3 : (∑ i∈Ico 151 163,runSpatial i)=383511231 := paid8

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H1144
