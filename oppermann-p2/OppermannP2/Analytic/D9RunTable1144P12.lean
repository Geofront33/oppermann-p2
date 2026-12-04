import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 259 4=true := by decide +kernel

private theorem checked0 : checkRuns 259 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 259 4=774585036 := by decide +kernel

private theorem valid0 : checkRuns 259 4=true := checked0

private theorem paid0 : (∑ i∈Ico 259 263,runSpatial i)=774585036 :=
  @append_run_cost 259 259 4 0 774585036 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 263 4=true := by decide +kernel

private theorem checked4 : checkRuns 263 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 263 4=880571925 := by decide +kernel

private theorem valid4 : checkRuns 259 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 259 267,runSpatial i)=1655156961 :=
  @append_run_cost 259 263 4 774585036 880571925 (by decide) paid0 word4

private theorem fast8 : fastRuns 267 4=true := by decide +kernel

private theorem checked8 : checkRuns 267 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 267 4=898843134 := by decide +kernel

private theorem valid8 : checkRuns 259 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 259 271,runSpatial i)=2554000095 :=
  @append_run_cost 259 267 4 1655156961 898843134 (by decide) paid4 word8

theorem checked_run_part12 : checkRuns 259 12=true := valid8

theorem paid_run_part12 : (∑ i∈Ico 259 271,runSpatial i)=2554000095 := paid8

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H1144
