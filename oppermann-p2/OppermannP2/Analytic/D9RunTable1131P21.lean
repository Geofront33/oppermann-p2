import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 366 4=true := by decide +kernel

private theorem checked0 : checkRuns 366 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 366 4=794140701 := by decide +kernel

private theorem valid0 : checkRuns 366 4=true := checked0

private theorem paid0 : (∑ i∈Ico 366 370,runSpatial i)=794140701 :=
  @append_run_cost 366 366 4 0 794140701 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 370 4=true := by decide +kernel

private theorem checked4 : checkRuns 370 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 370 4=764964588 := by decide +kernel

private theorem valid4 : checkRuns 366 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 366 374,runSpatial i)=1559105289 :=
  @append_run_cost 366 370 4 794140701 764964588 (by decide) paid0 word4

private theorem fast8 : fastRuns 374 4=true := by decide +kernel

private theorem checked8 : checkRuns 374 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 374 4=729336855 := by decide +kernel

private theorem valid8 : checkRuns 366 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 366 378,runSpatial i)=2288442144 :=
  @append_run_cost 366 374 4 1559105289 729336855 (by decide) paid4 word8

theorem checked_run_part21 : checkRuns 366 12=true := valid8

theorem paid_run_part21 : (∑ i∈Ico 366 378,runSpatial i)=2288442144 := paid8

#print axioms checked_run_part21
#print axioms paid_run_part21

end OppermannP2.D9Terminal.H1131
