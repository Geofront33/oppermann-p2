import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 511 4=true := by decide +kernel

private theorem checked0 : checkRuns 511 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 511 4=1555493791 := by decide +kernel

private theorem valid0 : checkRuns 511 4=true := checked0

private theorem paid0 : (∑ i∈Ico 511 515,runSpatial i)=1555493791 :=
  @append_run_cost 511 511 4 0 1555493791 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 515 4=true := by decide +kernel

private theorem checked4 : checkRuns 515 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 515 4=1855747561 := by decide +kernel

private theorem valid4 : checkRuns 511 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 511 519,runSpatial i)=3411241352 :=
  @append_run_cost 511 515 4 1555493791 1855747561 (by decide) paid0 word4

private theorem fast8 : fastRuns 519 4=true := by decide +kernel

private theorem checked8 : checkRuns 519 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 519 4=2132808990 := by decide +kernel

private theorem valid8 : checkRuns 511 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 511 523,runSpatial i)=5544050342 :=
  @append_run_cost 511 519 4 3411241352 2132808990 (by decide) paid4 word8

theorem checked_run_part33 : checkRuns 511 12=true := valid8

theorem paid_run_part33 : (∑ i∈Ico 511 523,runSpatial i)=5544050342 := paid8

#print axioms checked_run_part33
#print axioms paid_run_part33

end OppermannP2.D9Terminal.H1144
