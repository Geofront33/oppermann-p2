import OppermannP2.Analytic.D9RunTableFast752

namespace OppermannP2.D9Terminal.H752

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 155 4=true := by decide +kernel

private theorem checked0 : checkRuns 155 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 155 4=2987160222 := by decide +kernel

private theorem valid0 : checkRuns 155 4=true := checked0

private theorem paid0 : (∑ i∈Ico 155 159,runSpatial i)=2987160222 :=
  @append_run_cost 155 155 4 0 2987160222 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 159 4=true := by decide +kernel

private theorem checked4 : checkRuns 159 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 159 4=3073082495 := by decide +kernel

private theorem valid4 : checkRuns 155 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 155 163,runSpatial i)=6060242717 :=
  @append_run_cost 155 159 4 2987160222 3073082495 (by decide) paid0 word4

private theorem fast8 : fastRuns 163 4=true := by decide +kernel

private theorem checked8 : checkRuns 163 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 163 4=3111959138 := by decide +kernel

private theorem valid8 : checkRuns 155 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 155 167,runSpatial i)=9172201855 :=
  @append_run_cost 155 163 4 6060242717 3111959138 (by decide) paid4 word8

private theorem fast12 : fastRuns 167 4=true := by decide +kernel

private theorem checked12 : checkRuns 167 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 167 4=3080593893 := by decide +kernel

private theorem valid12 : checkRuns 155 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 155 171,runSpatial i)=12252795748 :=
  @append_run_cost 155 167 4 9172201855 3080593893 (by decide) paid8 word12

private theorem fast16 : fastRuns 171 4=true := by decide +kernel

private theorem checked16 : checkRuns 171 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 171 4=3058062671 := by decide +kernel

private theorem valid16 : checkRuns 155 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 155 175,runSpatial i)=15310858419 :=
  @append_run_cost 155 171 4 12252795748 3058062671 (by decide) paid12 word16

private theorem fast20 : fastRuns 175 4=true := by decide +kernel

private theorem checked20 : checkRuns 175 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 175 4=3048524275 := by decide +kernel

private theorem valid20 : checkRuns 155 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 155 179,runSpatial i)=18359382694 :=
  @append_run_cost 155 175 4 15310858419 3048524275 (by decide) paid16 word20

theorem checked_run_part3 : checkRuns 155 24=true := valid20

theorem paid_run_part3 : (∑ i∈Ico 155 179,runSpatial i)=18359382694 := paid20

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H752
