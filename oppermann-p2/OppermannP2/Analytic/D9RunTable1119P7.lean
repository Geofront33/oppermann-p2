import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 197 4=true := by decide +kernel

private theorem checked0 : checkRuns 197 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 197 4=391546688 := by decide +kernel

private theorem valid0 : checkRuns 197 4=true := checked0

private theorem paid0 : (∑ i∈Ico 197 201,runSpatial i)=391546688 :=
  @append_run_cost 197 197 4 0 391546688 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 201 4=true := by decide +kernel

private theorem checked4 : checkRuns 201 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 201 4=400662154 := by decide +kernel

private theorem valid4 : checkRuns 197 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 197 205,runSpatial i)=792208842 :=
  @append_run_cost 197 201 4 391546688 400662154 (by decide) paid0 word4

private theorem fast8 : fastRuns 205 4=true := by decide +kernel

private theorem checked8 : checkRuns 205 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 205 4=410721354 := by decide +kernel

private theorem valid8 : checkRuns 197 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 197 209,runSpatial i)=1202930196 :=
  @append_run_cost 197 205 4 792208842 410721354 (by decide) paid4 word8

theorem checked_run_part7 : checkRuns 197 12=true := valid8

theorem paid_run_part7 : (∑ i∈Ico 197 209,runSpatial i)=1202930196 := paid8

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H1119
