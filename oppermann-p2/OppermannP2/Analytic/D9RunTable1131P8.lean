import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 210 4=true := by decide +kernel

private theorem checked0 : checkRuns 210 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 210 4=412049144 := by decide +kernel

private theorem valid0 : checkRuns 210 4=true := checked0

private theorem paid0 : (∑ i∈Ico 210 214,runSpatial i)=412049144 :=
  @append_run_cost 210 210 4 0 412049144 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 214 4=true := by decide +kernel

private theorem checked4 : checkRuns 214 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 214 4=411019533 := by decide +kernel

private theorem valid4 : checkRuns 210 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 210 218,runSpatial i)=823068677 :=
  @append_run_cost 210 214 4 412049144 411019533 (by decide) paid0 word4

private theorem fast8 : fastRuns 218 4=true := by decide +kernel

private theorem checked8 : checkRuns 218 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 218 4=471669198 := by decide +kernel

private theorem valid8 : checkRuns 210 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 210 222,runSpatial i)=1294737875 :=
  @append_run_cost 210 218 4 823068677 471669198 (by decide) paid4 word8

theorem checked_run_part8 : checkRuns 210 12=true := valid8

theorem paid_run_part8 : (∑ i∈Ico 210 222,runSpatial i)=1294737875 := paid8

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H1131
