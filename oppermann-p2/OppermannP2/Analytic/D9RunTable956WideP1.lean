import OppermannP2.Analytic.D9RunTableFast956Wide

namespace OppermannP2.D9Terminal.H956Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 117 4=true := by decide +kernel

private theorem checked0 : checkRuns 117 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 117 4=346038557 := by decide +kernel

private theorem valid0 : checkRuns 117 4=true := checked0

private theorem paid0 : (∑ i∈Ico 117 121,runSpatial i)=346038557 :=
  @append_run_cost 117 117 4 0 346038557 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 121 4=true := by decide +kernel

private theorem checked4 : checkRuns 121 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 121 4=343944481 := by decide +kernel

private theorem valid4 : checkRuns 117 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 117 125,runSpatial i)=689983038 :=
  @append_run_cost 117 121 4 346038557 343944481 (by decide) paid0 word4

private theorem fast8 : fastRuns 125 4=true := by decide +kernel

private theorem checked8 : checkRuns 125 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 125 4=411597117 := by decide +kernel

private theorem valid8 : checkRuns 117 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 117 129,runSpatial i)=1101580155 :=
  @append_run_cost 117 125 4 689983038 411597117 (by decide) paid4 word8

private theorem fast12 : fastRuns 129 4=true := by decide +kernel

private theorem checked12 : checkRuns 129 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 129 4=340561193 := by decide +kernel

private theorem valid12 : checkRuns 117 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 117 133,runSpatial i)=1442141348 :=
  @append_run_cost 117 129 4 1101580155 340561193 (by decide) paid8 word12

private theorem fast16 : fastRuns 133 4=true := by decide +kernel

private theorem checked16 : checkRuns 133 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 133 4=290316005 := by decide +kernel

private theorem valid16 : checkRuns 117 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 117 137,runSpatial i)=1732457353 :=
  @append_run_cost 117 133 4 1442141348 290316005 (by decide) paid12 word16

private theorem fast20 : fastRuns 137 4=true := by decide +kernel

private theorem checked20 : checkRuns 137 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 137 4=241973247 := by decide +kernel

private theorem valid20 : checkRuns 117 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 117 141,runSpatial i)=1974430600 :=
  @append_run_cost 117 137 4 1732457353 241973247 (by decide) paid16 word20

theorem checked_run_part1 : checkRuns 117 24=true := valid20

theorem paid_run_part1 : (∑ i∈Ico 117 141,runSpatial i)=1974430600 := paid20

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H956Wide
