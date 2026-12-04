import OppermannP2.Analytic.D9RunTableFast704

namespace OppermannP2.D9Terminal.H704

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 286 4=true := by decide +kernel

private theorem checked0 : checkRuns 286 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 286 4=3051382978 := by decide +kernel

private theorem valid0 : checkRuns 286 4=true := checked0

private theorem paid0 : (∑ i∈Ico 286 290,runSpatial i)=3051382978 :=
  @append_run_cost 286 286 4 0 3051382978 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 290 4=true := by decide +kernel

private theorem checked4 : checkRuns 290 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 290 4=3021011704 := by decide +kernel

private theorem valid4 : checkRuns 286 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 286 294,runSpatial i)=6072394682 :=
  @append_run_cost 286 290 4 3051382978 3021011704 (by decide) paid0 word4

private theorem fast8 : fastRuns 294 4=true := by decide +kernel

private theorem checked8 : checkRuns 294 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 294 4=3885658369 := by decide +kernel

private theorem valid8 : checkRuns 286 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 286 298,runSpatial i)=9958053051 :=
  @append_run_cost 286 294 4 6072394682 3885658369 (by decide) paid4 word8

private theorem fast12 : fastRuns 298 4=true := by decide +kernel

private theorem checked12 : checkRuns 298 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 298 4=4151290277 := by decide +kernel

private theorem valid12 : checkRuns 286 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 286 302,runSpatial i)=14109343328 :=
  @append_run_cost 286 298 4 9958053051 4151290277 (by decide) paid8 word12

private theorem fast16 : fastRuns 302 4=true := by decide +kernel

private theorem checked16 : checkRuns 302 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 302 4=4106571577 := by decide +kernel

private theorem valid16 : checkRuns 286 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 286 306,runSpatial i)=18215914905 :=
  @append_run_cost 286 302 4 14109343328 4106571577 (by decide) paid12 word16

private theorem fast20 : fastRuns 306 4=true := by decide +kernel

private theorem checked20 : checkRuns 306 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 306 4=4505076735 := by decide +kernel

private theorem valid20 : checkRuns 286 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 286 310,runSpatial i)=22720991640 :=
  @append_run_cost 286 306 4 18215914905 4505076735 (by decide) paid16 word20

theorem checked_run_part9 : checkRuns 286 24=true := valid20

theorem paid_run_part9 : (∑ i∈Ico 286 310,runSpatial i)=22720991640 := paid20

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H704
