import OppermannP2.Analytic.D9RunTableFast972Wide

namespace OppermannP2.D9Terminal.H972Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 141 4=true := by decide +kernel

private theorem checked0 : checkRuns 141 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 141 4=440639362 := by decide +kernel

private theorem valid0 : checkRuns 141 4=true := checked0

private theorem paid0 : (∑ i∈Ico 141 145,runSpatial i)=440639362 :=
  @append_run_cost 141 141 4 0 440639362 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 145 4=true := by decide +kernel

private theorem checked4 : checkRuns 145 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 145 4=363169886 := by decide +kernel

private theorem valid4 : checkRuns 141 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 141 149,runSpatial i)=803809248 :=
  @append_run_cost 141 145 4 440639362 363169886 (by decide) paid0 word4

private theorem fast8 : fastRuns 149 4=true := by decide +kernel

private theorem checked8 : checkRuns 149 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 149 4=375956319 := by decide +kernel

private theorem valid8 : checkRuns 141 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 141 153,runSpatial i)=1179765567 :=
  @append_run_cost 141 149 4 803809248 375956319 (by decide) paid4 word8

private theorem fast12 : fastRuns 153 4=true := by decide +kernel

private theorem checked12 : checkRuns 153 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 153 4=376141226 := by decide +kernel

private theorem valid12 : checkRuns 141 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 141 157,runSpatial i)=1555906793 :=
  @append_run_cost 141 153 4 1179765567 376141226 (by decide) paid8 word12

private theorem fast16 : fastRuns 157 4=true := by decide +kernel

private theorem checked16 : checkRuns 157 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 157 4=376278155 := by decide +kernel

private theorem valid16 : checkRuns 141 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 141 161,runSpatial i)=1932184948 :=
  @append_run_cost 141 157 4 1555906793 376278155 (by decide) paid12 word16

private theorem fast20 : fastRuns 161 4=true := by decide +kernel

private theorem checked20 : checkRuns 161 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 161 4=556261180 := by decide +kernel

private theorem valid20 : checkRuns 141 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 141 165,runSpatial i)=2488446128 :=
  @append_run_cost 141 161 4 1932184948 556261180 (by decide) paid16 word20

theorem checked_run_part2 : checkRuns 141 24=true := valid20

theorem paid_run_part2 : (∑ i∈Ico 141 165,runSpatial i)=2488446128 := paid20

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H972Wide
