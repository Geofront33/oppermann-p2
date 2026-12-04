import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 126 4=true := by decide +kernel

private theorem checked0 : checkRuns 126 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 126 4=134244686 := by decide +kernel

private theorem valid0 : checkRuns 126 4=true := checked0

private theorem paid0 : (∑ i∈Ico 126 130,runSpatial i)=134244686 :=
  @append_run_cost 126 126 4 0 134244686 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 130 4=true := by decide +kernel

private theorem checked4 : checkRuns 130 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 130 4=133251409 := by decide +kernel

private theorem valid4 : checkRuns 126 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 126 134,runSpatial i)=267496095 :=
  @append_run_cost 126 130 4 134244686 133251409 (by decide) paid0 word4

private theorem fast8 : fastRuns 134 4=true := by decide +kernel

private theorem checked8 : checkRuns 134 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 134 4=132310839 := by decide +kernel

private theorem valid8 : checkRuns 126 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 126 138,runSpatial i)=399806934 :=
  @append_run_cost 126 134 4 267496095 132310839 (by decide) paid4 word8

theorem checked_run_part1 : checkRuns 126 12=true := valid8

theorem paid_run_part1 : (∑ i∈Ico 126 138,runSpatial i)=399806934 := paid8

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H1131
