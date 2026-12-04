import OppermannP2.Analytic.D9RunTableFast789

namespace OppermannP2.D9Terminal.H789

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 203 4=true := by decide +kernel

private theorem checked0 : checkRuns 203 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 203 4=2899042473 := by decide +kernel

private theorem valid0 : checkRuns 203 4=true := checked0

private theorem paid0 : (∑ i∈Ico 203 207,runSpatial i)=2899042473 :=
  @append_run_cost 203 203 4 0 2899042473 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 207 4=true := by decide +kernel

private theorem checked4 : checkRuns 207 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 207 4=2828127442 := by decide +kernel

private theorem valid4 : checkRuns 203 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 203 211,runSpatial i)=5727169915 :=
  @append_run_cost 203 207 4 2899042473 2828127442 (by decide) paid0 word4

private theorem fast8 : fastRuns 211 4=true := by decide +kernel

private theorem checked8 : checkRuns 211 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 211 4=2159697780 := by decide +kernel

private theorem valid8 : checkRuns 203 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 203 215,runSpatial i)=7886867695 :=
  @append_run_cost 203 211 4 5727169915 2159697780 (by decide) paid4 word8

private theorem fast12 : fastRuns 215 4=true := by decide +kernel

private theorem checked12 : checkRuns 215 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 215 4=2387136881 := by decide +kernel

private theorem valid12 : checkRuns 203 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 203 219,runSpatial i)=10274004576 :=
  @append_run_cost 203 215 4 7886867695 2387136881 (by decide) paid8 word12

private theorem fast16 : fastRuns 219 4=true := by decide +kernel

private theorem checked16 : checkRuns 219 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 219 4=2287447672 := by decide +kernel

private theorem valid16 : checkRuns 203 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 203 223,runSpatial i)=12561452248 :=
  @append_run_cost 203 219 4 10274004576 2287447672 (by decide) paid12 word16

private theorem fast20 : fastRuns 223 4=true := by decide +kernel

private theorem checked20 : checkRuns 223 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 223 4=2178639537 := by decide +kernel

private theorem valid20 : checkRuns 203 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 203 227,runSpatial i)=14740091785 :=
  @append_run_cost 203 223 4 12561452248 2178639537 (by decide) paid16 word20

theorem checked_run_part5 : checkRuns 203 24=true := valid20

theorem paid_run_part5 : (∑ i∈Ico 203 227,runSpatial i)=14740091785 := paid20

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H789
