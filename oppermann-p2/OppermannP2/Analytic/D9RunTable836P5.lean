import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 204 4=true := by decide +kernel

private theorem checked0 : checkRuns 204 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 204 4=908850463 := by decide +kernel

private theorem valid0 : checkRuns 204 4=true := checked0

private theorem paid0 : (∑ i∈Ico 204 208,runSpatial i)=908850463 :=
  @append_run_cost 204 204 4 0 908850463 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 208 4=true := by decide +kernel

private theorem checked4 : checkRuns 208 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 208 4=907910984 := by decide +kernel

private theorem valid4 : checkRuns 204 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 204 212,runSpatial i)=1816761447 :=
  @append_run_cost 204 208 4 908850463 907910984 (by decide) paid0 word4

private theorem fast8 : fastRuns 212 4=true := by decide +kernel

private theorem checked8 : checkRuns 212 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 212 4=901657630 := by decide +kernel

private theorem valid8 : checkRuns 204 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 204 216,runSpatial i)=2718419077 :=
  @append_run_cost 204 212 4 1816761447 901657630 (by decide) paid4 word8

private theorem fast12 : fastRuns 216 4=true := by decide +kernel

private theorem checked12 : checkRuns 216 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 216 4=895699117 := by decide +kernel

private theorem valid12 : checkRuns 204 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 204 220,runSpatial i)=3614118194 :=
  @append_run_cost 204 216 4 2718419077 895699117 (by decide) paid8 word12

private theorem fast16 : fastRuns 220 4=true := by decide +kernel

private theorem checked16 : checkRuns 220 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 220 4=954871302 := by decide +kernel

private theorem valid16 : checkRuns 204 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 204 224,runSpatial i)=4568989496 :=
  @append_run_cost 204 220 4 3614118194 954871302 (by decide) paid12 word16

private theorem fast20 : fastRuns 224 4=true := by decide +kernel

private theorem checked20 : checkRuns 224 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 224 4=650844257 := by decide +kernel

private theorem valid20 : checkRuns 204 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 204 228,runSpatial i)=5219833753 :=
  @append_run_cost 204 224 4 4568989496 650844257 (by decide) paid16 word20

theorem checked_run_part5 : checkRuns 204 24=true := valid20

theorem paid_run_part5 : (∑ i∈Ico 204 228,runSpatial i)=5219833753 := paid20

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H836
