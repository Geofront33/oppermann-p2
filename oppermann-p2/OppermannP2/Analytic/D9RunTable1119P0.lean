import OppermannP2.Analytic.D9RunTableBase1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checked0 : checkRuns 113 4=true := by decide +kernel

private theorem word0 : runSpatialGroup 113 4=138003097 := by decide +kernel

private theorem valid0 : checkRuns 113 4=true := checked0

private theorem paid0 : (∑ i∈Ico 113 117,runSpatial i)=138003097 :=
  @append_run_cost 113 113 4 0 138003097 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem checked4 : checkRuns 117 4=true := by decide +kernel

private theorem word4 : runSpatialGroup 117 4=136811992 := by decide +kernel

private theorem valid4 : checkRuns 113 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 113 121,runSpatial i)=274815089 :=
  @append_run_cost 113 117 4 138003097 136811992 (by decide) paid0 word4

private theorem checked8 : checkRuns 121 4=true := by decide +kernel

private theorem word8 : runSpatialGroup 121 4=135691026 := by decide +kernel

private theorem valid8 : checkRuns 113 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 113 125,runSpatial i)=410506115 :=
  @append_run_cost 113 121 4 274815089 135691026 (by decide) paid4 word8

theorem checked_run_part0 : checkRuns 113 12=true := valid8

theorem paid_run_part0 : (∑ i∈Ico 113 125,runSpatial i)=410506115 := paid8

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H1119
