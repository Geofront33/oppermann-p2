import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 372 4=true := by decide +kernel

private theorem checked0 : checkRuns 372 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 372 4=1839766583 := by decide +kernel

private theorem valid0 : checkRuns 372 4=true := checked0

private theorem paid0 : (∑ i∈Ico 372 376,runSpatial i)=1839766583 :=
  @append_run_cost 372 372 4 0 1839766583 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 376 4=true := by decide +kernel

private theorem checked4 : checkRuns 376 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 376 4=1838808172 := by decide +kernel

private theorem valid4 : checkRuns 372 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 372 380,runSpatial i)=3678574755 :=
  @append_run_cost 372 376 4 1839766583 1838808172 (by decide) paid0 word4

private theorem fast8 : fastRuns 380 4=true := by decide +kernel

private theorem checked8 : checkRuns 380 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 380 4=2395345920 := by decide +kernel

private theorem valid8 : checkRuns 372 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 372 384,runSpatial i)=6073920675 :=
  @append_run_cost 372 380 4 3678574755 2395345920 (by decide) paid4 word8

private theorem fast12 : fastRuns 384 4=true := by decide +kernel

private theorem checked12 : checkRuns 384 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 384 4=2509061838 := by decide +kernel

private theorem valid12 : checkRuns 372 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 372 388,runSpatial i)=8582982513 :=
  @append_run_cost 372 384 4 6073920675 2509061838 (by decide) paid8 word12

private theorem fast16 : fastRuns 388 2=true := by decide +kernel

private theorem checked16 : checkRuns 388 2=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 388 2=1376754326 := by decide +kernel

private theorem valid16 : checkRuns 372 18=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 372 390,runSpatial i)=9959736839 :=
  @append_run_cost 372 388 2 8582982513 1376754326 (by decide) paid12 word16

theorem checked_run_part12 : checkRuns 372 18=true := valid16

theorem paid_run_part12 : (∑ i∈Ico 372 390,runSpatial i)=9959736839 := paid16

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H836
