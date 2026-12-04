import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 221 4=true := by decide +kernel

private theorem checked0 : checkRuns 221 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 221 4=540693745 := by decide +kernel

private theorem valid0 : checkRuns 221 4=true := checked0

private theorem paid0 : (∑ i∈Ico 221 225,runSpatial i)=540693745 :=
  @append_run_cost 221 221 4 0 540693745 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 225 4=true := by decide +kernel

private theorem checked4 : checkRuns 225 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 225 4=547469936 := by decide +kernel

private theorem valid4 : checkRuns 221 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 221 229,runSpatial i)=1088163681 :=
  @append_run_cost 221 225 4 540693745 547469936 (by decide) paid0 word4

private theorem fast8 : fastRuns 229 4=true := by decide +kernel

private theorem checked8 : checkRuns 229 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 229 4=561972995 := by decide +kernel

private theorem valid8 : checkRuns 221 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 221 233,runSpatial i)=1650136676 :=
  @append_run_cost 221 229 4 1088163681 561972995 (by decide) paid4 word8

theorem checked_run_part9 : checkRuns 221 12=true := valid8

theorem paid_run_part9 : (∑ i∈Ico 221 233,runSpatial i)=1650136676 := paid8

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H1119
