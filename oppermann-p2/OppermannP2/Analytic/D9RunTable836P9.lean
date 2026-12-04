import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 300 4=true := by decide +kernel

private theorem checked0 : checkRuns 300 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 300 4=579448731 := by decide +kernel

private theorem valid0 : checkRuns 300 4=true := checked0

private theorem paid0 : (∑ i∈Ico 300 304,runSpatial i)=579448731 :=
  @append_run_cost 300 300 4 0 579448731 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 304 4=true := by decide +kernel

private theorem checked4 : checkRuns 304 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 304 4=626176557 := by decide +kernel

private theorem valid4 : checkRuns 300 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 300 308,runSpatial i)=1205625288 :=
  @append_run_cost 300 304 4 579448731 626176557 (by decide) paid0 word4

private theorem fast8 : fastRuns 308 4=true := by decide +kernel

private theorem checked8 : checkRuns 308 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 308 4=601290516 := by decide +kernel

private theorem valid8 : checkRuns 300 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 300 312,runSpatial i)=1806915804 :=
  @append_run_cost 300 308 4 1205625288 601290516 (by decide) paid4 word8

private theorem fast12 : fastRuns 312 4=true := by decide +kernel

private theorem checked12 : checkRuns 312 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 312 4=628501797 := by decide +kernel

private theorem valid12 : checkRuns 300 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 300 316,runSpatial i)=2435417601 :=
  @append_run_cost 300 312 4 1806915804 628501797 (by decide) paid8 word12

private theorem fast16 : fastRuns 316 4=true := by decide +kernel

private theorem checked16 : checkRuns 316 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 316 4=562638439 := by decide +kernel

private theorem valid16 : checkRuns 300 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 300 320,runSpatial i)=2998056040 :=
  @append_run_cost 300 316 4 2435417601 562638439 (by decide) paid12 word16

private theorem fast20 : fastRuns 320 4=true := by decide +kernel

private theorem checked20 : checkRuns 320 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 320 4=579645568 := by decide +kernel

private theorem valid20 : checkRuns 300 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 300 324,runSpatial i)=3577701608 :=
  @append_run_cost 300 320 4 2998056040 579645568 (by decide) paid16 word20

theorem checked_run_part9 : checkRuns 300 24=true := valid20

theorem paid_run_part9 : (∑ i∈Ico 300 324,runSpatial i)=3577701608 := paid20

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H836
