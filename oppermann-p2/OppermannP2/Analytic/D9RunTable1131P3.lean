import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 150 4=true := by decide +kernel

private theorem checked0 : checkRuns 150 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 150 4=128989388 := by decide +kernel

private theorem valid0 : checkRuns 150 4=true := checked0

private theorem paid0 : (∑ i∈Ico 150 154,runSpatial i)=128989388 :=
  @append_run_cost 150 150 4 0 128989388 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 154 4=true := by decide +kernel

private theorem checked4 : checkRuns 154 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 154 4=128253571 := by decide +kernel

private theorem valid4 : checkRuns 150 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 150 158,runSpatial i)=257242959 :=
  @append_run_cost 150 154 4 128989388 128253571 (by decide) paid0 word4

private theorem fast8 : fastRuns 158 4=true := by decide +kernel

private theorem checked8 : checkRuns 158 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 158 4=127567374 := by decide +kernel

private theorem valid8 : checkRuns 150 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 150 162,runSpatial i)=384810333 :=
  @append_run_cost 150 158 4 257242959 127567374 (by decide) paid4 word8

theorem checked_run_part3 : checkRuns 150 12=true := valid8

theorem paid_run_part3 : (∑ i∈Ico 150 162,runSpatial i)=384810333 := paid8

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H1131
