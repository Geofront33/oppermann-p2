import OppermannP2.Analytic.D9RunTableBase1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checked0 : checkRuns 161 4=true := by decide +kernel

private theorem word0 : runSpatialGroup 161 4=179480333 := by decide +kernel

private theorem valid0 : checkRuns 161 4=true := checked0

private theorem paid0 : (∑ i∈Ico 161 165,runSpatial i)=179480333 :=
  @append_run_cost 161 161 4 0 179480333 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem checked4 : checkRuns 165 4=true := by decide +kernel

private theorem word4 : runSpatialGroup 165 4=180655193 := by decide +kernel

private theorem valid4 : checkRuns 161 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 161 169,runSpatial i)=360135526 :=
  @append_run_cost 161 165 4 179480333 180655193 (by decide) paid0 word4

private theorem checked8 : checkRuns 169 4=true := by decide +kernel

private theorem word8 : runSpatialGroup 169 4=170363215 := by decide +kernel

private theorem valid8 : checkRuns 161 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 161 173,runSpatial i)=530498741 :=
  @append_run_cost 161 169 4 360135526 170363215 (by decide) paid4 word8

theorem checked_run_part4 : checkRuns 161 12=true := valid8

theorem paid_run_part4 : (∑ i∈Ico 161 173,runSpatial i)=530498741 := paid8

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H1119
