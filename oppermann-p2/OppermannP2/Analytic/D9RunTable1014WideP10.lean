import OppermannP2.Analytic.D9RunTableFast1014Wide

namespace OppermannP2.D9Terminal.H1014Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 333 4=true := by decide +kernel

private theorem checked0 : checkRuns 333 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 333 4=1222059752 := by decide +kernel

private theorem valid0 : checkRuns 333 4=true := checked0

private theorem paid0 : (∑ i∈Ico 333 337,runSpatial i)=1222059752 :=
  @append_run_cost 333 333 4 0 1222059752 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 337 4=true := by decide +kernel

private theorem checked4 : checkRuns 337 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 337 4=1370681678 := by decide +kernel

private theorem valid4 : checkRuns 333 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 333 341,runSpatial i)=2592741430 :=
  @append_run_cost 333 337 4 1222059752 1370681678 (by decide) paid0 word4

private theorem fast8 : fastRuns 341 4=true := by decide +kernel

private theorem checked8 : checkRuns 341 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 341 4=1952737931 := by decide +kernel

private theorem valid8 : checkRuns 333 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 333 345,runSpatial i)=4545479361 :=
  @append_run_cost 333 341 4 2592741430 1952737931 (by decide) paid4 word8

private theorem fast12 : fastRuns 345 4=true := by decide +kernel

private theorem checked12 : checkRuns 345 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 345 4=1660926656 := by decide +kernel

private theorem valid12 : checkRuns 333 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 333 349,runSpatial i)=6206406017 :=
  @append_run_cost 333 345 4 4545479361 1660926656 (by decide) paid8 word12

private theorem fast16 : fastRuns 349 4=true := by decide +kernel

private theorem checked16 : checkRuns 349 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 349 4=1562260786 := by decide +kernel

private theorem valid16 : checkRuns 333 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 333 353,runSpatial i)=7768666803 :=
  @append_run_cost 333 349 4 6206406017 1562260786 (by decide) paid12 word16

private theorem fast20 : fastRuns 353 4=true := by decide +kernel

private theorem checked20 : checkRuns 353 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 353 4=1742738893 := by decide +kernel

private theorem valid20 : checkRuns 333 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 333 357,runSpatial i)=9511405696 :=
  @append_run_cost 333 353 4 7768666803 1742738893 (by decide) paid16 word20

theorem checked_run_part10 : checkRuns 333 24=true := valid20

theorem paid_run_part10 : (∑ i∈Ico 333 357,runSpatial i)=9511405696 := paid20

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H1014Wide
