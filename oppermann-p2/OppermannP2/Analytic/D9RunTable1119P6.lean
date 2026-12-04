import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 185 4=true := by decide +kernel

private theorem checked0 : checkRuns 185 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 185 4=301794882 := by decide +kernel

private theorem valid0 : checkRuns 185 4=true := checked0

private theorem paid0 : (∑ i∈Ico 185 189,runSpatial i)=301794882 :=
  @append_run_cost 185 185 4 0 301794882 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 189 4=true := by decide +kernel

private theorem checked4 : checkRuns 189 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 189 4=344433271 := by decide +kernel

private theorem valid4 : checkRuns 185 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 185 193,runSpatial i)=646228153 :=
  @append_run_cost 185 189 4 301794882 344433271 (by decide) paid0 word4

private theorem fast8 : fastRuns 193 4=true := by decide +kernel

private theorem checked8 : checkRuns 193 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 193 4=347161939 := by decide +kernel

private theorem valid8 : checkRuns 185 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 185 197,runSpatial i)=993390092 :=
  @append_run_cost 185 193 4 646228153 347161939 (by decide) paid4 word8

theorem checked_run_part6 : checkRuns 185 12=true := valid8

theorem paid_run_part6 : (∑ i∈Ico 185 197,runSpatial i)=993390092 := paid8

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H1119
