import OppermannP2.Analytic.D9RunTableFast1014Wide

namespace OppermannP2.D9Terminal.H1014Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 477 2=true := by decide +kernel

private theorem checked0 : checkRuns 477 2=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 477 2=3842562004 := by decide +kernel

private theorem valid0 : checkRuns 477 2=true := checked0

private theorem paid0 : (∑ i∈Ico 477 479,runSpatial i)=3842562004 :=
  @append_run_cost 477 477 2 0 3842562004 (by decide) (by simp only [Ico_self,sum_empty]) word0

theorem checked_run_part16 : checkRuns 477 2=true := valid0

theorem paid_run_part16 : (∑ i∈Ico 477 479,runSpatial i)=3842562004 := paid0

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1014Wide
