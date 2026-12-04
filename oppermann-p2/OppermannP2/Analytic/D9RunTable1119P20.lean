import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 353 4=true := by decide +kernel

private theorem checked0 : checkRuns 353 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 353 4=764457813 := by decide +kernel

private theorem valid0 : checkRuns 353 4=true := checked0

private theorem paid0 : (∑ i∈Ico 353 357,runSpatial i)=764457813 :=
  @append_run_cost 353 353 4 0 764457813 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 357 4=true := by decide +kernel

private theorem checked4 : checkRuns 357 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 357 4=824310118 := by decide +kernel

private theorem valid4 : checkRuns 353 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 353 361,runSpatial i)=1588767931 :=
  @append_run_cost 353 357 4 764457813 824310118 (by decide) paid0 word4

private theorem fast8 : fastRuns 361 4=true := by decide +kernel

private theorem checked8 : checkRuns 361 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 361 4=812297149 := by decide +kernel

private theorem valid8 : checkRuns 353 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 353 365,runSpatial i)=2401065080 :=
  @append_run_cost 353 361 4 1588767931 812297149 (by decide) paid4 word8

theorem checked_run_part20 : checkRuns 353 12=true := valid8

theorem paid_run_part20 : (∑ i∈Ico 353 365,runSpatial i)=2401065080 := paid8

#print axioms checked_run_part20
#print axioms paid_run_part20

end OppermannP2.D9Terminal.H1119
