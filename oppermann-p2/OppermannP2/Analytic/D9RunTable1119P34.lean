import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 521 4=true := by decide +kernel

private theorem checked0 : checkRuns 521 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 521 4=2956168393 := by decide +kernel

private theorem valid0 : checkRuns 521 4=true := checked0

private theorem paid0 : (∑ i∈Ico 521 525,runSpatial i)=2956168393 :=
  @append_run_cost 521 521 4 0 2956168393 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 525 4=true := by decide +kernel

private theorem checked4 : checkRuns 525 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 525 4=3532107502 := by decide +kernel

private theorem valid4 : checkRuns 521 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 521 529,runSpatial i)=6488275895 :=
  @append_run_cost 521 525 4 2956168393 3532107502 (by decide) paid0 word4

private theorem fast8 : fastRuns 529 2=true := by decide +kernel

private theorem checked8 : checkRuns 529 2=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 529 2=1946850471 := by decide +kernel

private theorem valid8 : checkRuns 521 10=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 521 531,runSpatial i)=8435126366 :=
  @append_run_cost 521 529 2 6488275895 1946850471 (by decide) paid4 word8

theorem checked_run_part34 : checkRuns 521 10=true := valid8

theorem paid_run_part34 : (∑ i∈Ico 521 531,runSpatial i)=8435126366 := paid8

#print axioms checked_run_part34
#print axioms paid_run_part34

end OppermannP2.D9Terminal.H1119
