import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 329 4=true := by decide +kernel

private theorem checked0 : checkRuns 329 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 329 4=847952553 := by decide +kernel

private theorem valid0 : checkRuns 329 4=true := checked0

private theorem paid0 : (∑ i∈Ico 329 333,runSpatial i)=847952553 :=
  @append_run_cost 329 329 4 0 847952553 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 333 4=true := by decide +kernel

private theorem checked4 : checkRuns 333 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 333 4=810265276 := by decide +kernel

private theorem valid4 : checkRuns 329 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 329 337,runSpatial i)=1658217829 :=
  @append_run_cost 329 333 4 847952553 810265276 (by decide) paid0 word4

private theorem fast8 : fastRuns 337 4=true := by decide +kernel

private theorem checked8 : checkRuns 337 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 337 4=899199881 := by decide +kernel

private theorem valid8 : checkRuns 329 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 329 341,runSpatial i)=2557417710 :=
  @append_run_cost 329 337 4 1658217829 899199881 (by decide) paid4 word8

theorem checked_run_part18 : checkRuns 329 12=true := valid8

theorem paid_run_part18 : (∑ i∈Ico 329 341,runSpatial i)=2557417710 := paid8

#print axioms checked_run_part18
#print axioms paid_run_part18

end OppermannP2.D9Terminal.H1119
