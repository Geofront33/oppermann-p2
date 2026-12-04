import OppermannP2.Analytic.D9RunTableFast926Wide

namespace OppermannP2.D9Terminal.H926Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 93 4=true := by decide +kernel

private theorem checked0 : checkRuns 93 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 93 4=752054844 := by decide +kernel

private theorem valid0 : checkRuns 93 4=true := checked0

private theorem paid0 : (∑ i∈Ico 93 97,runSpatial i)=752054844 :=
  @append_run_cost 93 93 4 0 752054844 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 97 4=true := by decide +kernel

private theorem checked4 : checkRuns 97 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 97 4=830353658 := by decide +kernel

private theorem valid4 : checkRuns 93 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 93 101,runSpatial i)=1582408502 :=
  @append_run_cost 93 97 4 752054844 830353658 (by decide) paid0 word4

private theorem fast8 : fastRuns 101 4=true := by decide +kernel

private theorem checked8 : checkRuns 101 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 101 4=822642095 := by decide +kernel

private theorem valid8 : checkRuns 93 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 93 105,runSpatial i)=2405050597 :=
  @append_run_cost 93 101 4 1582408502 822642095 (by decide) paid4 word8

private theorem fast12 : fastRuns 105 4=true := by decide +kernel

private theorem checked12 : checkRuns 105 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 105 4=815467966 := by decide +kernel

private theorem valid12 : checkRuns 93 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 93 109,runSpatial i)=3220518563 :=
  @append_run_cost 93 105 4 2405050597 815467966 (by decide) paid8 word12

private theorem fast16 : fastRuns 109 4=true := by decide +kernel

private theorem checked16 : checkRuns 109 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 109 4=808773658 := by decide +kernel

private theorem valid16 : checkRuns 93 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 93 113,runSpatial i)=4029292221 :=
  @append_run_cost 93 109 4 3220518563 808773658 (by decide) paid12 word16

private theorem fast20 : fastRuns 113 4=true := by decide +kernel

private theorem checked20 : checkRuns 113 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 113 4=488409656 := by decide +kernel

private theorem valid20 : checkRuns 93 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 93 117,runSpatial i)=4517701877 :=
  @append_run_cost 93 113 4 4029292221 488409656 (by decide) paid16 word20

theorem checked_run_part0 : checkRuns 93 24=true := valid20

theorem paid_run_part0 : (∑ i∈Ico 93 117,runSpatial i)=4517701877 := paid20

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H926Wide
