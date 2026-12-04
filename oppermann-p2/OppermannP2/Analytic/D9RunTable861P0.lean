import OppermannP2.Analytic.D9RunTableFast861

namespace OppermannP2.D9Terminal.H861

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 85 4=true := by decide +kernel

private theorem checked0 : checkRuns 85 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 85 4=289928272 := by decide +kernel

private theorem valid0 : checkRuns 85 4=true := checked0

private theorem paid0 : (∑ i∈Ico 85 89,runSpatial i)=289928272 :=
  @append_run_cost 85 85 4 0 289928272 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 89 4=true := by decide +kernel

private theorem checked4 : checkRuns 89 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 89 4=287039774 := by decide +kernel

private theorem valid4 : checkRuns 85 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 85 93,runSpatial i)=576968046 :=
  @append_run_cost 85 89 4 289928272 287039774 (by decide) paid0 word4

private theorem fast8 : fastRuns 93 4=true := by decide +kernel

private theorem checked8 : checkRuns 93 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 93 4=284347539 := by decide +kernel

private theorem valid8 : checkRuns 85 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 85 97,runSpatial i)=861315585 :=
  @append_run_cost 85 93 4 576968046 284347539 (by decide) paid4 word8

private theorem fast12 : fastRuns 97 4=true := by decide +kernel

private theorem checked12 : checkRuns 97 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 97 4=281865299 := by decide +kernel

private theorem valid12 : checkRuns 85 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 85 101,runSpatial i)=1143180884 :=
  @append_run_cost 85 97 4 861315585 281865299 (by decide) paid8 word12

private theorem fast16 : fastRuns 101 4=true := by decide +kernel

private theorem checked16 : checkRuns 101 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 101 4=278841611 := by decide +kernel

private theorem valid16 : checkRuns 85 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 85 105,runSpatial i)=1422022495 :=
  @append_run_cost 85 101 4 1143180884 278841611 (by decide) paid12 word16

private theorem fast20 : fastRuns 105 4=true := by decide +kernel

private theorem checked20 : checkRuns 105 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 105 4=274956985 := by decide +kernel

private theorem valid20 : checkRuns 85 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 85 109,runSpatial i)=1696979480 :=
  @append_run_cost 85 105 4 1422022495 274956985 (by decide) paid16 word20

theorem checked_run_part0 : checkRuns 85 24=true := valid20

theorem paid_run_part0 : (∑ i∈Ico 85 109,runSpatial i)=1696979480 := paid20

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H861
