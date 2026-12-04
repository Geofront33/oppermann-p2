import OppermannP2.Analytic.D9RunTableFast648

namespace OppermannP2.D9Terminal.H648

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 190 4=true := by decide +kernel

private theorem checked0 : checkRuns 190 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 190 4=1235727908 := by decide +kernel

private theorem valid0 : checkRuns 190 4=true := checked0

private theorem paid0 : (∑ i∈Ico 190 194,runSpatial i)=1235727908 :=
  @append_run_cost 190 190 4 0 1235727908 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 194 4=true := by decide +kernel

private theorem checked4 : checkRuns 194 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 194 4=1344626385 := by decide +kernel

private theorem valid4 : checkRuns 190 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 190 198,runSpatial i)=2580354293 :=
  @append_run_cost 190 194 4 1235727908 1344626385 (by decide) paid0 word4

private theorem fast8 : fastRuns 198 4=true := by decide +kernel

private theorem checked8 : checkRuns 198 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 198 4=1275424348 := by decide +kernel

private theorem valid8 : checkRuns 190 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 190 202,runSpatial i)=3855778641 :=
  @append_run_cost 190 198 4 2580354293 1275424348 (by decide) paid4 word8

private theorem fast12 : fastRuns 202 4=true := by decide +kernel

private theorem checked12 : checkRuns 202 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 202 4=1225307108 := by decide +kernel

private theorem valid12 : checkRuns 190 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 190 206,runSpatial i)=5081085749 :=
  @append_run_cost 190 202 4 3855778641 1225307108 (by decide) paid8 word12

private theorem fast16 : fastRuns 206 4=true := by decide +kernel

private theorem checked16 : checkRuns 206 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 206 4=1324110311 := by decide +kernel

private theorem valid16 : checkRuns 190 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 190 210,runSpatial i)=6405196060 :=
  @append_run_cost 190 206 4 5081085749 1324110311 (by decide) paid12 word16

private theorem fast20 : fastRuns 210 4=true := by decide +kernel

private theorem checked20 : checkRuns 210 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 210 4=1272907940 := by decide +kernel

private theorem valid20 : checkRuns 190 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 190 214,runSpatial i)=7678104000 :=
  @append_run_cost 190 210 4 6405196060 1272907940 (by decide) paid16 word20

theorem checked_run_part5 : checkRuns 190 24=true := valid20

theorem paid_run_part5 : (∑ i∈Ico 190 214,runSpatial i)=7678104000 := paid20

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H648
