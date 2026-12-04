import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 330 4=true := by decide +kernel

private theorem checked0 : checkRuns 330 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 330 4=885801897 := by decide +kernel

private theorem valid0 : checkRuns 330 4=true := checked0

private theorem paid0 : (∑ i∈Ico 330 334,runSpatial i)=885801897 :=
  @append_run_cost 330 330 4 0 885801897 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 334 4=true := by decide +kernel

private theorem checked4 : checkRuns 334 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 334 4=834378479 := by decide +kernel

private theorem valid4 : checkRuns 330 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 330 338,runSpatial i)=1720180376 :=
  @append_run_cost 330 334 4 885801897 834378479 (by decide) paid0 word4

private theorem fast8 : fastRuns 338 4=true := by decide +kernel

private theorem checked8 : checkRuns 338 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 338 4=811820614 := by decide +kernel

private theorem valid8 : checkRuns 330 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 330 342,runSpatial i)=2532000990 :=
  @append_run_cost 330 338 4 1720180376 811820614 (by decide) paid4 word8

theorem checked_run_part18 : checkRuns 330 12=true := valid8

theorem paid_run_part18 : (∑ i∈Ico 330 342,runSpatial i)=2532000990 := paid8

#print axioms checked_run_part18
#print axioms paid_run_part18

end OppermannP2.D9Terminal.H1131
