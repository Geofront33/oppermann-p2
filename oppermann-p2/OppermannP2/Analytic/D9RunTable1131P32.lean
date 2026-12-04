import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 498 4=true := by decide +kernel

private theorem checked0 : checkRuns 498 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 498 4=1593619132 := by decide +kernel

private theorem valid0 : checkRuns 498 4=true := checked0

private theorem paid0 : (∑ i∈Ico 498 502,runSpatial i)=1593619132 :=
  @append_run_cost 498 498 4 0 1593619132 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 502 4=true := by decide +kernel

private theorem checked4 : checkRuns 502 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 502 4=1575930235 := by decide +kernel

private theorem valid4 : checkRuns 498 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 498 506,runSpatial i)=3169549367 :=
  @append_run_cost 498 502 4 1593619132 1575930235 (by decide) paid0 word4

private theorem fast8 : fastRuns 506 4=true := by decide +kernel

private theorem checked8 : checkRuns 506 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 506 4=1564775810 := by decide +kernel

private theorem valid8 : checkRuns 498 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 498 510,runSpatial i)=4734325177 :=
  @append_run_cost 498 506 4 3169549367 1564775810 (by decide) paid4 word8

theorem checked_run_part32 : checkRuns 498 12=true := valid8

theorem paid_run_part32 : (∑ i∈Ico 498 510,runSpatial i)=4734325177 := paid8

#print axioms checked_run_part32
#print axioms paid_run_part32

end OppermannP2.D9Terminal.H1131
