import OppermannP2.Analytic.D9RunTableFast658

namespace OppermannP2.D9Terminal.H658

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 214 4=true := by decide +kernel

private theorem checked0 : checkRuns 214 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 214 4=2080937241 := by decide +kernel

private theorem valid0 : checkRuns 214 4=true := checked0

private theorem paid0 : (∑ i∈Ico 214 218,runSpatial i)=2080937241 :=
  @append_run_cost 214 214 4 0 2080937241 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 218 4=true := by decide +kernel

private theorem checked4 : checkRuns 218 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 218 4=2027570966 := by decide +kernel

private theorem valid4 : checkRuns 214 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 214 222,runSpatial i)=4108508207 :=
  @append_run_cost 214 218 4 2080937241 2027570966 (by decide) paid0 word4

private theorem fast8 : fastRuns 222 4=true := by decide +kernel

private theorem checked8 : checkRuns 222 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 222 4=1895551488 := by decide +kernel

private theorem valid8 : checkRuns 214 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 214 226,runSpatial i)=6004059695 :=
  @append_run_cost 214 222 4 4108508207 1895551488 (by decide) paid4 word8

private theorem fast12 : fastRuns 226 4=true := by decide +kernel

private theorem checked12 : checkRuns 226 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 226 4=1808243059 := by decide +kernel

private theorem valid12 : checkRuns 214 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 214 230,runSpatial i)=7812302754 :=
  @append_run_cost 214 226 4 6004059695 1808243059 (by decide) paid8 word12

private theorem fast16 : fastRuns 230 4=true := by decide +kernel

private theorem checked16 : checkRuns 230 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 230 4=1676774490 := by decide +kernel

private theorem valid16 : checkRuns 214 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 214 234,runSpatial i)=9489077244 :=
  @append_run_cost 214 230 4 7812302754 1676774490 (by decide) paid12 word16

private theorem fast20 : fastRuns 234 4=true := by decide +kernel

private theorem checked20 : checkRuns 234 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 234 4=1851231824 := by decide +kernel

private theorem valid20 : checkRuns 214 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 214 238,runSpatial i)=11340309068 :=
  @append_run_cost 214 234 4 9489077244 1851231824 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 214 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 214 238,runSpatial i)=11340309068 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H658
