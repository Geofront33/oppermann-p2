import OppermannP2.Analytic.D9RunTableFast761

namespace OppermannP2.D9Terminal.H761

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 83 4=true := by decide +kernel

private theorem checked0 : checkRuns 83 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 83 4=906800679 := by decide +kernel

private theorem valid0 : checkRuns 83 4=true := checked0

private theorem paid0 : (∑ i∈Ico 83 87,runSpatial i)=906800679 :=
  @append_run_cost 83 83 4 0 906800679 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 87 4=true := by decide +kernel

private theorem checked4 : checkRuns 87 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 87 4=894868300 := by decide +kernel

private theorem valid4 : checkRuns 83 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 83 91,runSpatial i)=1801668979 :=
  @append_run_cost 83 87 4 906800679 894868300 (by decide) paid0 word4

private theorem fast8 : fastRuns 91 4=true := by decide +kernel

private theorem checked8 : checkRuns 91 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 91 4=883633378 := by decide +kernel

private theorem valid8 : checkRuns 83 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 83 95,runSpatial i)=2685302357 :=
  @append_run_cost 83 91 4 1801668979 883633378 (by decide) paid4 word8

private theorem fast12 : fastRuns 95 4=true := by decide +kernel

private theorem checked12 : checkRuns 95 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 95 4=873182779 := by decide +kernel

private theorem valid12 : checkRuns 83 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 83 99,runSpatial i)=3558485136 :=
  @append_run_cost 83 95 4 2685302357 873182779 (by decide) paid8 word12

private theorem fast16 : fastRuns 99 4=true := by decide +kernel

private theorem checked16 : checkRuns 99 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 99 4=863647277 := by decide +kernel

private theorem valid16 : checkRuns 83 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 83 103,runSpatial i)=4422132413 :=
  @append_run_cost 83 99 4 3558485136 863647277 (by decide) paid12 word16

private theorem fast20 : fastRuns 103 4=true := by decide +kernel

private theorem checked20 : checkRuns 103 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 103 4=856320848 := by decide +kernel

private theorem valid20 : checkRuns 83 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 83 107,runSpatial i)=5278453261 :=
  @append_run_cost 83 103 4 4422132413 856320848 (by decide) paid16 word20

theorem checked_run_part0 : checkRuns 83 24=true := valid20

theorem paid_run_part0 : (∑ i∈Ico 83 107,runSpatial i)=5278453261 := paid20

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H761
