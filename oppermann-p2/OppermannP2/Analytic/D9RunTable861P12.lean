import OppermannP2.Analytic.D9RunTableFast861

namespace OppermannP2.D9Terminal.H861

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 373 4=true := by decide +kernel

private theorem checked0 : checkRuns 373 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 373 4=3559945520 := by decide +kernel

private theorem valid0 : checkRuns 373 4=true := checked0

private theorem paid0 : (∑ i∈Ico 373 377,runSpatial i)=3559945520 :=
  @append_run_cost 373 373 4 0 3559945520 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 377 4=true := by decide +kernel

private theorem checked4 : checkRuns 377 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 377 4=3523298825 := by decide +kernel

private theorem valid4 : checkRuns 373 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 373 381,runSpatial i)=7083244345 :=
  @append_run_cost 373 377 4 3559945520 3523298825 (by decide) paid0 word4

private theorem fast8 : fastRuns 381 4=true := by decide +kernel

private theorem checked8 : checkRuns 381 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 381 4=3856583555 := by decide +kernel

private theorem valid8 : checkRuns 373 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 373 385,runSpatial i)=10939827900 :=
  @append_run_cost 373 381 4 7083244345 3856583555 (by decide) paid4 word8

private theorem fast12 : fastRuns 385 4=true := by decide +kernel

private theorem checked12 : checkRuns 385 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 385 4=4885097208 := by decide +kernel

private theorem valid12 : checkRuns 373 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 373 389,runSpatial i)=15824925108 :=
  @append_run_cost 373 385 4 10939827900 4885097208 (by decide) paid8 word12

private theorem fast16 : fastRuns 389 4=true := by decide +kernel

private theorem checked16 : checkRuns 389 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 389 4=4882792544 := by decide +kernel

private theorem valid16 : checkRuns 373 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 373 393,runSpatial i)=20707717652 :=
  @append_run_cost 373 389 4 15824925108 4882792544 (by decide) paid12 word16

private theorem fast20 : fastRuns 393 4=true := by decide +kernel

private theorem checked20 : checkRuns 393 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 393 4=5841095144 := by decide +kernel

private theorem valid20 : checkRuns 373 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 373 397,runSpatial i)=26548812796 :=
  @append_run_cost 373 393 4 20707717652 5841095144 (by decide) paid16 word20

theorem checked_run_part12 : checkRuns 373 24=true := valid20

theorem paid_run_part12 : (∑ i∈Ico 373 397,runSpatial i)=26548812796 := paid20

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H861
