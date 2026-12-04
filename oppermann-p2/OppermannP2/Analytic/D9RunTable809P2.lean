import OppermannP2.Analytic.D9RunTableFast809

namespace OppermannP2.D9Terminal.H809

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 131 4=true := by decide +kernel

private theorem checked0 : checkRuns 131 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 131 4=963046885 := by decide +kernel

private theorem valid0 : checkRuns 131 4=true := checked0

private theorem paid0 : (∑ i∈Ico 131 135,runSpatial i)=963046885 :=
  @append_run_cost 131 131 4 0 963046885 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 135 4=true := by decide +kernel

private theorem checked4 : checkRuns 135 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 135 4=989865771 := by decide +kernel

private theorem valid4 : checkRuns 131 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 131 139,runSpatial i)=1952912656 :=
  @append_run_cost 131 135 4 963046885 989865771 (by decide) paid0 word4

private theorem fast8 : fastRuns 139 4=true := by decide +kernel

private theorem checked8 : checkRuns 139 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 139 4=1007811617 := by decide +kernel

private theorem valid8 : checkRuns 131 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 131 143,runSpatial i)=2960724273 :=
  @append_run_cost 131 139 4 1952912656 1007811617 (by decide) paid4 word8

private theorem fast12 : fastRuns 143 4=true := by decide +kernel

private theorem checked12 : checkRuns 143 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 143 4=1155288576 := by decide +kernel

private theorem valid12 : checkRuns 131 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 131 147,runSpatial i)=4116012849 :=
  @append_run_cost 131 143 4 2960724273 1155288576 (by decide) paid8 word12

private theorem fast16 : fastRuns 147 4=true := by decide +kernel

private theorem checked16 : checkRuns 147 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 147 4=1181072716 := by decide +kernel

private theorem valid16 : checkRuns 131 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 131 151,runSpatial i)=5297085565 :=
  @append_run_cost 131 147 4 4116012849 1181072716 (by decide) paid12 word16

private theorem fast20 : fastRuns 151 4=true := by decide +kernel

private theorem checked20 : checkRuns 151 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 151 4=1352411014 := by decide +kernel

private theorem valid20 : checkRuns 131 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 131 155,runSpatial i)=6649496579 :=
  @append_run_cost 131 151 4 5297085565 1352411014 (by decide) paid16 word20

theorem checked_run_part2 : checkRuns 131 24=true := valid20

theorem paid_run_part2 : (∑ i∈Ico 131 155,runSpatial i)=6649496579 := paid20

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H809
