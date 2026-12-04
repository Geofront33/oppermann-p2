import OppermannP2.Analytic.D9RunTableFast882

namespace OppermannP2.D9Terminal.H882

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 397 4=true := by decide +kernel

private theorem checked0 : checkRuns 397 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 397 4=4160683830 := by decide +kernel

private theorem valid0 : checkRuns 397 4=true := checked0

private theorem paid0 : (∑ i∈Ico 397 401,runSpatial i)=4160683830 :=
  @append_run_cost 397 397 4 0 4160683830 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 401 4=true := by decide +kernel

private theorem checked4 : checkRuns 401 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 401 4=6154377110 := by decide +kernel

private theorem valid4 : checkRuns 397 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 397 405,runSpatial i)=10315060940 :=
  @append_run_cost 397 401 4 4160683830 6154377110 (by decide) paid0 word4

private theorem fast8 : fastRuns 405 4=true := by decide +kernel

private theorem checked8 : checkRuns 405 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 405 4=7946050376 := by decide +kernel

private theorem valid8 : checkRuns 397 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 397 409,runSpatial i)=18261111316 :=
  @append_run_cost 397 405 4 10315060940 7946050376 (by decide) paid4 word8

private theorem fast12 : fastRuns 409 4=true := by decide +kernel

private theorem checked12 : checkRuns 409 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 409 4=7166092837 := by decide +kernel

private theorem valid12 : checkRuns 397 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 397 413,runSpatial i)=25427204153 :=
  @append_run_cost 397 409 4 18261111316 7166092837 (by decide) paid8 word12

private theorem fast16 : fastRuns 413 1=true := by decide +kernel

private theorem checked16 : checkRuns 413 1=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 413 1=1487271985 := by decide +kernel

private theorem valid16 : checkRuns 397 17=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 397 414,runSpatial i)=26914476138 :=
  @append_run_cost 397 413 1 25427204153 1487271985 (by decide) paid12 word16

theorem checked_run_part13 : checkRuns 397 17=true := valid16

theorem paid_run_part13 : (∑ i∈Ico 397 414,runSpatial i)=26914476138 := paid16

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H882
