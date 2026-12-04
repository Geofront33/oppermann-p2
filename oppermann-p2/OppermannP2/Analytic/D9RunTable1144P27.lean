import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 439 4=true := by decide +kernel

private theorem checked0 : checkRuns 439 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 439 4=707756768 := by decide +kernel

private theorem valid0 : checkRuns 439 4=true := checked0

private theorem paid0 : (∑ i∈Ico 439 443,runSpatial i)=707756768 :=
  @append_run_cost 439 439 4 0 707756768 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 443 4=true := by decide +kernel

private theorem checked4 : checkRuns 443 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 443 4=635368228 := by decide +kernel

private theorem valid4 : checkRuns 439 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 439 447,runSpatial i)=1343124996 :=
  @append_run_cost 439 443 4 707756768 635368228 (by decide) paid0 word4

private theorem fast8 : fastRuns 447 4=true := by decide +kernel

private theorem checked8 : checkRuns 447 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 447 4=656771228 := by decide +kernel

private theorem valid8 : checkRuns 439 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 439 451,runSpatial i)=1999896224 :=
  @append_run_cost 439 447 4 1343124996 656771228 (by decide) paid4 word8

theorem checked_run_part27 : checkRuns 439 12=true := valid8

theorem paid_run_part27 : (∑ i∈Ico 439 451,runSpatial i)=1999896224 := paid8

#print axioms checked_run_part27
#print axioms paid_run_part27

end OppermannP2.D9Terminal.H1144
