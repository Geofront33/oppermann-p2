import OppermannP2.Analytic.D9RunTableFast926Wide

namespace OppermannP2.D9Terminal.H926Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 165 4=true := by decide +kernel

private theorem checked0 : checkRuns 165 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 165 4=854772663 := by decide +kernel

private theorem valid0 : checkRuns 165 4=true := checked0

private theorem paid0 : (∑ i∈Ico 165 169,runSpatial i)=854772663 :=
  @append_run_cost 165 165 4 0 854772663 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 169 4=true := by decide +kernel

private theorem checked4 : checkRuns 169 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 169 4=1427106916 := by decide +kernel

private theorem valid4 : checkRuns 165 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 165 173,runSpatial i)=2281879579 :=
  @append_run_cost 165 169 4 854772663 1427106916 (by decide) paid0 word4

private theorem fast8 : fastRuns 173 4=true := by decide +kernel

private theorem checked8 : checkRuns 173 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 173 4=1459713651 := by decide +kernel

private theorem valid8 : checkRuns 165 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 165 177,runSpatial i)=3741593230 :=
  @append_run_cost 165 173 4 2281879579 1459713651 (by decide) paid4 word8

private theorem fast12 : fastRuns 177 4=true := by decide +kernel

private theorem checked12 : checkRuns 177 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 177 4=1511108770 := by decide +kernel

private theorem valid12 : checkRuns 165 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 165 181,runSpatial i)=5252702000 :=
  @append_run_cost 165 177 4 3741593230 1511108770 (by decide) paid8 word12

private theorem fast16 : fastRuns 181 4=true := by decide +kernel

private theorem checked16 : checkRuns 181 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 181 4=1155810380 := by decide +kernel

private theorem valid16 : checkRuns 165 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 165 185,runSpatial i)=6408512380 :=
  @append_run_cost 165 181 4 5252702000 1155810380 (by decide) paid12 word16

private theorem fast20 : fastRuns 185 4=true := by decide +kernel

private theorem checked20 : checkRuns 185 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 185 4=1175312329 := by decide +kernel

private theorem valid20 : checkRuns 165 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 165 189,runSpatial i)=7583824709 :=
  @append_run_cost 165 185 4 6408512380 1175312329 (by decide) paid16 word20

theorem checked_run_part3 : checkRuns 165 24=true := valid20

theorem paid_run_part3 : (∑ i∈Ico 165 189,runSpatial i)=7583824709 := paid20

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H926Wide
