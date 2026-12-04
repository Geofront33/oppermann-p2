import OppermannP2.Analytic.D9RunTableFast752

namespace OppermannP2.D9Terminal.H752

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 323 4=true := by decide +kernel

private theorem checked0 : checkRuns 323 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 323 4=4154438702 := by decide +kernel

private theorem valid0 : checkRuns 323 4=true := checked0

private theorem paid0 : (∑ i∈Ico 323 327,runSpatial i)=4154438702 :=
  @append_run_cost 323 323 4 0 4154438702 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 327 4=true := by decide +kernel

private theorem checked4 : checkRuns 327 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 327 4=4519983752 := by decide +kernel

private theorem valid4 : checkRuns 323 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 323 331,runSpatial i)=8674422454 :=
  @append_run_cost 323 327 4 4154438702 4519983752 (by decide) paid0 word4

private theorem fast8 : fastRuns 331 4=true := by decide +kernel

private theorem checked8 : checkRuns 331 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 331 4=5670938405 := by decide +kernel

private theorem valid8 : checkRuns 323 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 323 335,runSpatial i)=14345360859 :=
  @append_run_cost 323 331 4 8674422454 5670938405 (by decide) paid4 word8

private theorem fast12 : fastRuns 335 4=true := by decide +kernel

private theorem checked12 : checkRuns 335 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 335 4=5615689761 := by decide +kernel

private theorem valid12 : checkRuns 323 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 323 339,runSpatial i)=19961050620 :=
  @append_run_cost 323 335 4 14345360859 5615689761 (by decide) paid8 word12

private theorem fast16 : fastRuns 339 4=true := by decide +kernel

private theorem checked16 : checkRuns 339 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 339 4=6714758926 := by decide +kernel

private theorem valid16 : checkRuns 323 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 323 343,runSpatial i)=26675809546 :=
  @append_run_cost 323 339 4 19961050620 6714758926 (by decide) paid12 word16

private theorem fast20 : fastRuns 343 4=true := by decide +kernel

private theorem checked20 : checkRuns 343 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 343 4=7628140020 := by decide +kernel

private theorem valid20 : checkRuns 323 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 323 347,runSpatial i)=34303949566 :=
  @append_run_cost 323 343 4 26675809546 7628140020 (by decide) paid16 word20

theorem checked_run_part10 : checkRuns 323 24=true := valid20

theorem paid_run_part10 : (∑ i∈Ico 323 347,runSpatial i)=34303949566 := paid20

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H752
