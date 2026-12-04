import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 354 4=true := by decide +kernel

private theorem checked0 : checkRuns 354 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 354 4=792543514 := by decide +kernel

private theorem valid0 : checkRuns 354 4=true := checked0

private theorem paid0 : (∑ i∈Ico 354 358,runSpatial i)=792543514 :=
  @append_run_cost 354 354 4 0 792543514 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 358 4=true := by decide +kernel

private theorem checked4 : checkRuns 358 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 358 4=739280400 := by decide +kernel

private theorem valid4 : checkRuns 354 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 354 362,runSpatial i)=1531823914 :=
  @append_run_cost 354 358 4 792543514 739280400 (by decide) paid0 word4

private theorem fast8 : fastRuns 362 4=true := by decide +kernel

private theorem checked8 : checkRuns 362 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 362 4=834614788 := by decide +kernel

private theorem valid8 : checkRuns 354 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 354 366,runSpatial i)=2366438702 :=
  @append_run_cost 354 362 4 1531823914 834614788 (by decide) paid4 word8

theorem checked_run_part20 : checkRuns 354 12=true := valid8

theorem paid_run_part20 : (∑ i∈Ico 354 366,runSpatial i)=2366438702 := paid8

#print axioms checked_run_part20
#print axioms paid_run_part20

end OppermannP2.D9Terminal.H1131
