import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 180 4=true := by decide +kernel

private theorem checked0 : checkRuns 180 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 180 4=638929920 := by decide +kernel

private theorem valid0 : checkRuns 180 4=true := checked0

private theorem paid0 : (∑ i∈Ico 180 184,runSpatial i)=638929920 :=
  @append_run_cost 180 180 4 0 638929920 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 184 4=true := by decide +kernel

private theorem checked4 : checkRuns 184 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 184 4=658933898 := by decide +kernel

private theorem valid4 : checkRuns 180 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 180 188,runSpatial i)=1297863818 :=
  @append_run_cost 180 184 4 638929920 658933898 (by decide) paid0 word4

private theorem fast8 : fastRuns 188 4=true := by decide +kernel

private theorem checked8 : checkRuns 188 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 188 4=763194474 := by decide +kernel

private theorem valid8 : checkRuns 180 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 180 192,runSpatial i)=2061058292 :=
  @append_run_cost 180 188 4 1297863818 763194474 (by decide) paid4 word8

private theorem fast12 : fastRuns 192 4=true := by decide +kernel

private theorem checked12 : checkRuns 192 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 192 4=877727181 := by decide +kernel

private theorem valid12 : checkRuns 180 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 180 196,runSpatial i)=2938785473 :=
  @append_run_cost 180 192 4 2061058292 877727181 (by decide) paid8 word12

private theorem fast16 : fastRuns 196 4=true := by decide +kernel

private theorem checked16 : checkRuns 196 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 196 4=909406774 := by decide +kernel

private theorem valid16 : checkRuns 180 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 180 200,runSpatial i)=3848192247 :=
  @append_run_cost 180 196 4 2938785473 909406774 (by decide) paid12 word16

private theorem fast20 : fastRuns 200 4=true := by decide +kernel

private theorem checked20 : checkRuns 200 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 200 4=913818364 := by decide +kernel

private theorem valid20 : checkRuns 180 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 180 204,runSpatial i)=4762010611 :=
  @append_run_cost 180 200 4 3848192247 913818364 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 180 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 180 204,runSpatial i)=4762010611 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H836
