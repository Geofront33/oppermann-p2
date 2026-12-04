import OppermannP2.Analytic.D9RunTableFast653

namespace OppermannP2.D9Terminal.H653

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 70 4=true := by decide +kernel

private theorem checked0 : checkRuns 70 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 70 4=605731892 := by decide +kernel

private theorem valid0 : checkRuns 70 4=true := checked0

private theorem paid0 : (∑ i∈Ico 70 74,runSpatial i)=605731892 :=
  @append_run_cost 70 70 4 0 605731892 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 74 4=true := by decide +kernel

private theorem checked4 : checkRuns 74 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 74 4=665320555 := by decide +kernel

private theorem valid4 : checkRuns 70 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 70 78,runSpatial i)=1271052447 :=
  @append_run_cost 70 74 4 605731892 665320555 (by decide) paid0 word4

private theorem fast8 : fastRuns 78 4=true := by decide +kernel

private theorem checked8 : checkRuns 78 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 78 4=656007225 := by decide +kernel

private theorem valid8 : checkRuns 70 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 70 82,runSpatial i)=1927059672 :=
  @append_run_cost 70 78 4 1271052447 656007225 (by decide) paid4 word8

private theorem fast12 : fastRuns 82 4=true := by decide +kernel

private theorem checked12 : checkRuns 82 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 82 4=647826052 := by decide +kernel

private theorem valid12 : checkRuns 70 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 70 86,runSpatial i)=2574885724 :=
  @append_run_cost 70 82 4 1927059672 647826052 (by decide) paid8 word12

private theorem fast16 : fastRuns 86 4=true := by decide +kernel

private theorem checked16 : checkRuns 86 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 86 4=642788177 := by decide +kernel

private theorem valid16 : checkRuns 70 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 70 90,runSpatial i)=3217673901 :=
  @append_run_cost 70 86 4 2574885724 642788177 (by decide) paid12 word16

private theorem fast20 : fastRuns 90 4=true := by decide +kernel

private theorem checked20 : checkRuns 90 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 90 4=658004296 := by decide +kernel

private theorem valid20 : checkRuns 70 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 70 94,runSpatial i)=3875678197 :=
  @append_run_cost 70 90 4 3217673901 658004296 (by decide) paid16 word20

theorem checked_run_part0 : checkRuns 70 24=true := valid20

theorem paid_run_part0 : (∑ i∈Ico 70 94,runSpatial i)=3875678197 := paid20

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H653
