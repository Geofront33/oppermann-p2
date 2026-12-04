import OppermannP2.Analytic.D9RunTableFast701

namespace OppermannP2.D9Terminal.H701

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 310 4=true := by decide +kernel

private theorem checked0 : checkRuns 310 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 310 4=5755339886 := by decide +kernel

private theorem valid0 : checkRuns 310 4=true := checked0

private theorem paid0 : (∑ i∈Ico 310 314,runSpatial i)=5755339886 :=
  @append_run_cost 310 310 4 0 5755339886 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 314 4=true := by decide +kernel

private theorem checked4 : checkRuns 314 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 314 4=6376208106 := by decide +kernel

private theorem valid4 : checkRuns 310 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 310 318,runSpatial i)=12131547992 :=
  @append_run_cost 310 314 4 5755339886 6376208106 (by decide) paid0 word4

private theorem fast8 : fastRuns 318 4=true := by decide +kernel

private theorem checked8 : checkRuns 318 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 318 4=7437216049 := by decide +kernel

private theorem valid8 : checkRuns 310 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 310 322,runSpatial i)=19568764041 :=
  @append_run_cost 310 318 4 12131547992 7437216049 (by decide) paid4 word8

private theorem fast12 : fastRuns 322 2=true := by decide +kernel

private theorem checked12 : checkRuns 322 2=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 322 2=3671950340 := by decide +kernel

private theorem valid12 : checkRuns 310 14=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 310 324,runSpatial i)=23240714381 :=
  @append_run_cost 310 322 2 19568764041 3671950340 (by decide) paid8 word12

theorem checked_run_part10 : checkRuns 310 14=true := valid12

theorem paid_run_part10 : (∑ i∈Ico 310 324,runSpatial i)=23240714381 := paid12

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H701
