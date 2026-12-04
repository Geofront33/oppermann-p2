import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 307 4=true := by decide +kernel

private theorem checked0 : checkRuns 307 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 307 4=1060263742 := by decide +kernel

private theorem valid0 : checkRuns 307 4=true := checked0

private theorem paid0 : (∑ i∈Ico 307 311,runSpatial i)=1060263742 :=
  @append_run_cost 307 307 4 0 1060263742 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 311 4=true := by decide +kernel

private theorem checked4 : checkRuns 311 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 311 4=1057515699 := by decide +kernel

private theorem valid4 : checkRuns 307 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 307 315,runSpatial i)=2117779441 :=
  @append_run_cost 307 311 4 1060263742 1057515699 (by decide) paid0 word4

private theorem fast8 : fastRuns 315 4=true := by decide +kernel

private theorem checked8 : checkRuns 315 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 315 4=807729716 := by decide +kernel

private theorem valid8 : checkRuns 307 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 307 319,runSpatial i)=2925509157 :=
  @append_run_cost 307 315 4 2117779441 807729716 (by decide) paid4 word8

theorem checked_run_part16 : checkRuns 307 12=true := valid8

theorem paid_run_part16 : (∑ i∈Ico 307 319,runSpatial i)=2925509157 := paid8

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1144
