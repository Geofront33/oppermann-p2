import OppermannP2.Analytic.D9RunTableFast722

namespace OppermannP2.D9Terminal.H722

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 118 4=true := by decide +kernel

private theorem checked0 : checkRuns 118 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 118 4=615038490 := by decide +kernel

private theorem valid0 : checkRuns 118 4=true := checked0

private theorem paid0 : (∑ i∈Ico 118 122,runSpatial i)=615038490 :=
  @append_run_cost 118 118 4 0 615038490 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 122 4=true := by decide +kernel

private theorem checked4 : checkRuns 122 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 122 4=710334475 := by decide +kernel

private theorem valid4 : checkRuns 118 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 118 126,runSpatial i)=1325372965 :=
  @append_run_cost 118 122 4 615038490 710334475 (by decide) paid0 word4

private theorem fast8 : fastRuns 126 4=true := by decide +kernel

private theorem checked8 : checkRuns 126 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 126 4=816364866 := by decide +kernel

private theorem valid8 : checkRuns 118 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 118 130,runSpatial i)=2141737831 :=
  @append_run_cost 118 126 4 1325372965 816364866 (by decide) paid4 word8

private theorem fast12 : fastRuns 130 4=true := by decide +kernel

private theorem checked12 : checkRuns 130 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 130 4=842503808 := by decide +kernel

private theorem valid12 : checkRuns 118 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 118 134,runSpatial i)=2984241639 :=
  @append_run_cost 118 130 4 2141737831 842503808 (by decide) paid8 word12

private theorem fast16 : fastRuns 134 4=true := by decide +kernel

private theorem checked16 : checkRuns 134 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 134 4=978374872 := by decide +kernel

private theorem valid16 : checkRuns 118 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 118 138,runSpatial i)=3962616511 :=
  @append_run_cost 118 134 4 2984241639 978374872 (by decide) paid12 word16

private theorem fast20 : fastRuns 138 4=true := by decide +kernel

private theorem checked20 : checkRuns 138 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 138 4=1122124080 := by decide +kernel

private theorem valid20 : checkRuns 118 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 118 142,runSpatial i)=5084740591 :=
  @append_run_cost 118 138 4 3962616511 1122124080 (by decide) paid16 word20

theorem checked_run_part2 : checkRuns 118 24=true := valid20

theorem paid_run_part2 : (∑ i∈Ico 118 142,runSpatial i)=5084740591 := paid20

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H722
