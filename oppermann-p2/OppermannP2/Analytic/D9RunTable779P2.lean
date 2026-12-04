import OppermannP2.Analytic.D9RunTableFast779

namespace OppermannP2.D9Terminal.H779

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 131 4=true := by decide +kernel

private theorem checked0 : checkRuns 131 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 131 4=1312934158 := by decide +kernel

private theorem valid0 : checkRuns 131 4=true := checked0

private theorem paid0 : (∑ i∈Ico 131 135,runSpatial i)=1312934158 :=
  @append_run_cost 131 131 4 0 1312934158 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 135 4=true := by decide +kernel

private theorem checked4 : checkRuns 135 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 135 4=1497330767 := by decide +kernel

private theorem valid4 : checkRuns 131 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 131 139,runSpatial i)=2810264925 :=
  @append_run_cost 131 135 4 1312934158 1497330767 (by decide) paid0 word4

private theorem fast8 : fastRuns 139 4=true := by decide +kernel

private theorem checked8 : checkRuns 139 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 139 4=1731592271 := by decide +kernel

private theorem valid8 : checkRuns 131 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 131 143,runSpatial i)=4541857196 :=
  @append_run_cost 131 139 4 2810264925 1731592271 (by decide) paid4 word8

private theorem fast12 : fastRuns 143 4=true := by decide +kernel

private theorem checked12 : checkRuns 143 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 143 4=1756063080 := by decide +kernel

private theorem valid12 : checkRuns 131 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 131 147,runSpatial i)=6297920276 :=
  @append_run_cost 131 143 4 4541857196 1756063080 (by decide) paid8 word12

private theorem fast16 : fastRuns 147 4=true := by decide +kernel

private theorem checked16 : checkRuns 147 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 147 4=1798458881 := by decide +kernel

private theorem valid16 : checkRuns 131 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 131 151,runSpatial i)=8096379157 :=
  @append_run_cost 131 147 4 6297920276 1798458881 (by decide) paid12 word16

private theorem fast20 : fastRuns 151 4=true := by decide +kernel

private theorem checked20 : checkRuns 151 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 151 4=2073815075 := by decide +kernel

private theorem valid20 : checkRuns 131 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 131 155,runSpatial i)=10170194232 :=
  @append_run_cost 131 151 4 8096379157 2073815075 (by decide) paid16 word20

theorem checked_run_part2 : checkRuns 131 24=true := valid20

theorem paid_run_part2 : (∑ i∈Ico 131 155,runSpatial i)=10170194232 := paid20

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H779
