import OppermannP2.Analytic.D9RunTableFast871

namespace OppermannP2.D9Terminal.H871

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 133 4=true := by decide +kernel

private theorem checked0 : checkRuns 133 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 133 4=450197152 := by decide +kernel

private theorem valid0 : checkRuns 133 4=true := checked0

private theorem paid0 : (∑ i∈Ico 133 137,runSpatial i)=450197152 :=
  @append_run_cost 133 133 4 0 450197152 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 137 4=true := by decide +kernel

private theorem checked4 : checkRuns 137 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 137 4=451502196 := by decide +kernel

private theorem valid4 : checkRuns 133 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 133 141,runSpatial i)=901699348 :=
  @append_run_cost 133 137 4 450197152 451502196 (by decide) paid0 word4

private theorem fast8 : fastRuns 141 4=true := by decide +kernel

private theorem checked8 : checkRuns 141 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 141 4=568029531 := by decide +kernel

private theorem valid8 : checkRuns 133 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 133 145,runSpatial i)=1469728879 :=
  @append_run_cost 133 141 4 901699348 568029531 (by decide) paid4 word8

private theorem fast12 : fastRuns 145 4=true := by decide +kernel

private theorem checked12 : checkRuns 145 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 145 4=527764046 := by decide +kernel

private theorem valid12 : checkRuns 133 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 133 149,runSpatial i)=1997492925 :=
  @append_run_cost 133 145 4 1469728879 527764046 (by decide) paid8 word12

private theorem fast16 : fastRuns 149 4=true := by decide +kernel

private theorem checked16 : checkRuns 149 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 149 4=827959492 := by decide +kernel

private theorem valid16 : checkRuns 133 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 133 153,runSpatial i)=2825452417 :=
  @append_run_cost 133 149 4 1997492925 827959492 (by decide) paid12 word16

private theorem fast20 : fastRuns 153 4=true := by decide +kernel

private theorem checked20 : checkRuns 153 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 153 4=626901351 := by decide +kernel

private theorem valid20 : checkRuns 133 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 133 157,runSpatial i)=3452353768 :=
  @append_run_cost 133 153 4 2825452417 626901351 (by decide) paid16 word20

theorem checked_run_part2 : checkRuns 133 24=true := valid20

theorem paid_run_part2 : (∑ i∈Ico 133 157,runSpatial i)=3452353768 := paid20

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H871
