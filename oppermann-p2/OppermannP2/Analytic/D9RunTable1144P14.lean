import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 283 4=true := by decide +kernel

private theorem checked0 : checkRuns 283 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 283 4=1059104715 := by decide +kernel

private theorem valid0 : checkRuns 283 4=true := checked0

private theorem paid0 : (∑ i∈Ico 283 287,runSpatial i)=1059104715 :=
  @append_run_cost 283 283 4 0 1059104715 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 287 4=true := by decide +kernel

private theorem checked4 : checkRuns 287 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 287 4=1053160178 := by decide +kernel

private theorem valid4 : checkRuns 283 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 283 291,runSpatial i)=2112264893 :=
  @append_run_cost 283 287 4 1059104715 1053160178 (by decide) paid0 word4

private theorem fast8 : fastRuns 291 4=true := by decide +kernel

private theorem checked8 : checkRuns 291 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 291 4=1054355081 := by decide +kernel

private theorem valid8 : checkRuns 283 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 283 295,runSpatial i)=3166619974 :=
  @append_run_cost 283 291 4 2112264893 1054355081 (by decide) paid4 word8

theorem checked_run_part14 : checkRuns 283 12=true := valid8

theorem paid_run_part14 : (∑ i∈Ico 283 295,runSpatial i)=3166619974 := paid8

#print axioms checked_run_part14
#print axioms paid_run_part14

end OppermannP2.D9Terminal.H1144
