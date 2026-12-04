import OppermannP2.Analytic.D9RunTableFast726

namespace OppermannP2.D9Terminal.H726

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 94 4=true := by decide +kernel

private theorem checked0 : checkRuns 94 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 94 4=276714025 := by decide +kernel

private theorem valid0 : checkRuns 94 4=true := checked0

private theorem paid0 : (∑ i∈Ico 94 98,runSpatial i)=276714025 :=
  @append_run_cost 94 94 4 0 276714025 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 98 4=true := by decide +kernel

private theorem checked4 : checkRuns 98 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 98 4=276444464 := by decide +kernel

private theorem valid4 : checkRuns 94 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 94 102,runSpatial i)=553158489 :=
  @append_run_cost 94 98 4 276714025 276444464 (by decide) paid0 word4

private theorem fast8 : fastRuns 102 4=true := by decide +kernel

private theorem checked8 : checkRuns 102 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 102 4=286838149 := by decide +kernel

private theorem valid8 : checkRuns 94 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 94 106,runSpatial i)=839996638 :=
  @append_run_cost 94 102 4 553158489 286838149 (by decide) paid4 word8

private theorem fast12 : fastRuns 106 4=true := by decide +kernel

private theorem checked12 : checkRuns 106 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 106 4=379034917 := by decide +kernel

private theorem valid12 : checkRuns 94 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 94 110,runSpatial i)=1219031555 :=
  @append_run_cost 94 106 4 839996638 379034917 (by decide) paid8 word12

private theorem fast16 : fastRuns 110 4=true := by decide +kernel

private theorem checked16 : checkRuns 110 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 110 4=515201072 := by decide +kernel

private theorem valid16 : checkRuns 94 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 94 114,runSpatial i)=1734232627 :=
  @append_run_cost 94 110 4 1219031555 515201072 (by decide) paid12 word16

private theorem fast20 : fastRuns 114 4=true := by decide +kernel

private theorem checked20 : checkRuns 114 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 114 4=529343962 := by decide +kernel

private theorem valid20 : checkRuns 94 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 94 118,runSpatial i)=2263576589 :=
  @append_run_cost 94 114 4 1734232627 529343962 (by decide) paid16 word20

theorem checked_run_part1 : checkRuns 94 24=true := valid20

theorem paid_run_part1 : (∑ i∈Ico 94 118,runSpatial i)=2263576589 := paid20

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H726
