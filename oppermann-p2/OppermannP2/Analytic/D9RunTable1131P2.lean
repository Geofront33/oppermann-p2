import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 138 4=true := by decide +kernel

private theorem checked0 : checkRuns 138 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 138 4=131417292 := by decide +kernel

private theorem valid0 : checkRuns 138 4=true := checked0

private theorem paid0 : (∑ i∈Ico 138 142,runSpatial i)=131417292 :=
  @append_run_cost 138 138 4 0 131417292 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 142 4=true := by decide +kernel

private theorem checked4 : checkRuns 142 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 142 4=130568202 := by decide +kernel

private theorem valid4 : checkRuns 138 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 138 146,runSpatial i)=261985494 :=
  @append_run_cost 138 142 4 131417292 130568202 (by decide) paid0 word4

private theorem fast8 : fastRuns 146 4=true := by decide +kernel

private theorem checked8 : checkRuns 146 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 146 4=129759785 := by decide +kernel

private theorem valid8 : checkRuns 138 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 138 150,runSpatial i)=391745279 :=
  @append_run_cost 138 146 4 261985494 129759785 (by decide) paid4 word8

theorem checked_run_part2 : checkRuns 138 12=true := valid8

theorem paid_run_part2 : (∑ i∈Ico 138 150,runSpatial i)=391745279 := paid8

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H1131
