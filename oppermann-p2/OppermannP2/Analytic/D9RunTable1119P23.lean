import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 389 4=true := by decide +kernel

private theorem checked0 : checkRuns 389 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 389 4=788787112 := by decide +kernel

private theorem valid0 : checkRuns 389 4=true := checked0

private theorem paid0 : (∑ i∈Ico 389 393,runSpatial i)=788787112 :=
  @append_run_cost 389 389 4 0 788787112 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 393 4=true := by decide +kernel

private theorem checked4 : checkRuns 393 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 393 4=748035216 := by decide +kernel

private theorem valid4 : checkRuns 389 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 389 397,runSpatial i)=1536822328 :=
  @append_run_cost 389 393 4 788787112 748035216 (by decide) paid0 word4

private theorem fast8 : fastRuns 397 4=true := by decide +kernel

private theorem checked8 : checkRuns 397 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 397 4=715051097 := by decide +kernel

private theorem valid8 : checkRuns 389 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 389 401,runSpatial i)=2251873425 :=
  @append_run_cost 389 397 4 1536822328 715051097 (by decide) paid4 word8

theorem checked_run_part23 : checkRuns 389 12=true := valid8

theorem paid_run_part23 : (∑ i∈Ico 389 401,runSpatial i)=2251873425 := paid8

#print axioms checked_run_part23
#print axioms paid_run_part23

end OppermannP2.D9Terminal.H1119
