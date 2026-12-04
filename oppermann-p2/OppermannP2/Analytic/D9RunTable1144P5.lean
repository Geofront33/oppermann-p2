import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 175 4=true := by decide +kernel

private theorem checked0 : checkRuns 175 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 175 4=173371645 := by decide +kernel

private theorem valid0 : checkRuns 175 4=true := checked0

private theorem paid0 : (∑ i∈Ico 175 179,runSpatial i)=173371645 :=
  @append_run_cost 175 175 4 0 173371645 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 179 4=true := by decide +kernel

private theorem checked4 : checkRuns 179 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 179 4=234087580 := by decide +kernel

private theorem valid4 : checkRuns 175 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 175 183,runSpatial i)=407459225 :=
  @append_run_cost 175 179 4 173371645 234087580 (by decide) paid0 word4

private theorem fast8 : fastRuns 183 4=true := by decide +kernel

private theorem checked8 : checkRuns 183 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 183 4=265658227 := by decide +kernel

private theorem valid8 : checkRuns 175 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 175 187,runSpatial i)=673117452 :=
  @append_run_cost 175 183 4 407459225 265658227 (by decide) paid4 word8

theorem checked_run_part5 : checkRuns 175 12=true := valid8

theorem paid_run_part5 : (∑ i∈Ico 175 187,runSpatial i)=673117452 := paid8

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H1144
