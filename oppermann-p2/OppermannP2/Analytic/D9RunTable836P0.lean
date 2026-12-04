import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 84 4=true := by decide +kernel

private theorem checked0 : checkRuns 84 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 84 4=138536277 := by decide +kernel

private theorem valid0 : checkRuns 84 4=true := checked0

private theorem paid0 : (∑ i∈Ico 84 88,runSpatial i)=138536277 :=
  @append_run_cost 84 84 4 0 138536277 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 88 4=true := by decide +kernel

private theorem checked4 : checkRuns 88 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 88 4=162177333 := by decide +kernel

private theorem valid4 : checkRuns 84 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 84 92,runSpatial i)=300713610 :=
  @append_run_cost 84 88 4 138536277 162177333 (by decide) paid0 word4

private theorem fast8 : fastRuns 92 4=true := by decide +kernel

private theorem checked8 : checkRuns 92 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 92 4=160501378 := by decide +kernel

private theorem valid8 : checkRuns 84 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 84 96,runSpatial i)=461214988 :=
  @append_run_cost 84 92 4 300713610 160501378 (by decide) paid4 word8

private theorem fast12 : fastRuns 96 4=true := by decide +kernel

private theorem checked12 : checkRuns 96 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 96 4=158949040 := by decide +kernel

private theorem valid12 : checkRuns 84 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 84 100,runSpatial i)=620164028 :=
  @append_run_cost 84 96 4 461214988 158949040 (by decide) paid8 word12

private theorem fast16 : fastRuns 100 4=true := by decide +kernel

private theorem checked16 : checkRuns 100 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 100 4=157508933 := by decide +kernel

private theorem valid16 : checkRuns 84 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 84 104,runSpatial i)=777672961 :=
  @append_run_cost 84 100 4 620164028 157508933 (by decide) paid12 word16

private theorem fast20 : fastRuns 104 4=true := by decide +kernel

private theorem checked20 : checkRuns 104 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 104 4=156167310 := by decide +kernel

private theorem valid20 : checkRuns 84 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 84 108,runSpatial i)=933840271 :=
  @append_run_cost 84 104 4 777672961 156167310 (by decide) paid16 word20

theorem checked_run_part0 : checkRuns 84 24=true := valid20

theorem paid_run_part0 : (∑ i∈Ico 84 108,runSpatial i)=933840271 := paid20

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H836
