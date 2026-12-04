import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 234 4=true := by decide +kernel

private theorem checked0 : checkRuns 234 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 234 4=628172855 := by decide +kernel

private theorem valid0 : checkRuns 234 4=true := checked0

private theorem paid0 : (∑ i∈Ico 234 238,runSpatial i)=628172855 :=
  @append_run_cost 234 234 4 0 628172855 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 238 4=true := by decide +kernel

private theorem checked4 : checkRuns 238 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 238 4=637787228 := by decide +kernel

private theorem valid4 : checkRuns 234 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 234 242,runSpatial i)=1265960083 :=
  @append_run_cost 234 238 4 628172855 637787228 (by decide) paid0 word4

private theorem fast8 : fastRuns 242 4=true := by decide +kernel

private theorem checked8 : checkRuns 242 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 242 4=654015989 := by decide +kernel

private theorem valid8 : checkRuns 234 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 234 246,runSpatial i)=1919976072 :=
  @append_run_cost 234 242 4 1265960083 654015989 (by decide) paid4 word8

theorem checked_run_part10 : checkRuns 234 12=true := valid8

theorem paid_run_part10 : (∑ i∈Ico 234 246,runSpatial i)=1919976072 := paid8

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H1131
