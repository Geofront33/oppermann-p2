import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 187 4=true := by decide +kernel

private theorem checked0 : checkRuns 187 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 187 4=299978191 := by decide +kernel

private theorem valid0 : checkRuns 187 4=true := checked0

private theorem paid0 : (∑ i∈Ico 187 191,runSpatial i)=299978191 :=
  @append_run_cost 187 187 4 0 299978191 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 191 4=true := by decide +kernel

private theorem checked4 : checkRuns 191 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 191 4=300461703 := by decide +kernel

private theorem valid4 : checkRuns 187 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 187 195,runSpatial i)=600439894 :=
  @append_run_cost 187 191 4 299978191 300461703 (by decide) paid0 word4

private theorem fast8 : fastRuns 195 4=true := by decide +kernel

private theorem checked8 : checkRuns 195 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 195 4=339604422 := by decide +kernel

private theorem valid8 : checkRuns 187 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 187 199,runSpatial i)=940044316 :=
  @append_run_cost 187 195 4 600439894 339604422 (by decide) paid4 word8

theorem checked_run_part6 : checkRuns 187 12=true := valid8

theorem paid_run_part6 : (∑ i∈Ico 187 199,runSpatial i)=940044316 := paid8

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H1144
