import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 367 4=true := by decide +kernel

private theorem checked0 : checkRuns 367 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 367 4=823452443 := by decide +kernel

private theorem valid0 : checkRuns 367 4=true := checked0

private theorem paid0 : (∑ i∈Ico 367 371,runSpatial i)=823452443 :=
  @append_run_cost 367 367 4 0 823452443 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 371 4=true := by decide +kernel

private theorem checked4 : checkRuns 371 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 371 4=783978832 := by decide +kernel

private theorem valid4 : checkRuns 367 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 367 375,runSpatial i)=1607431275 :=
  @append_run_cost 367 371 4 823452443 783978832 (by decide) paid0 word4

private theorem fast8 : fastRuns 375 4=true := by decide +kernel

private theorem checked8 : checkRuns 375 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 375 4=763679741 := by decide +kernel

private theorem valid8 : checkRuns 367 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 367 379,runSpatial i)=2371111016 :=
  @append_run_cost 367 375 4 1607431275 763679741 (by decide) paid4 word8

theorem checked_run_part21 : checkRuns 367 12=true := valid8

theorem paid_run_part21 : (∑ i∈Ico 367 379,runSpatial i)=2371111016 := paid8

#print axioms checked_run_part21
#print axioms paid_run_part21

end OppermannP2.D9Terminal.H1144
