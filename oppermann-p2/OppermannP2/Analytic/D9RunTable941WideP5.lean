import OppermannP2.Analytic.D9RunTableFast941Wide

namespace OppermannP2.D9Terminal.H941Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 213 4=true := by decide +kernel

private theorem checked0 : checkRuns 213 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 213 4=1929629897 := by decide +kernel

private theorem valid0 : checkRuns 213 4=true := checked0

private theorem paid0 : (∑ i∈Ico 213 217,runSpatial i)=1929629897 :=
  @append_run_cost 213 213 4 0 1929629897 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 217 4=true := by decide +kernel

private theorem checked4 : checkRuns 217 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 217 4=2197798271 := by decide +kernel

private theorem valid4 : checkRuns 213 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 213 221,runSpatial i)=4127428168 :=
  @append_run_cost 213 217 4 1929629897 2197798271 (by decide) paid0 word4

private theorem fast8 : fastRuns 221 4=true := by decide +kernel

private theorem checked8 : checkRuns 221 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 221 4=3163687617 := by decide +kernel

private theorem valid8 : checkRuns 213 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 213 225,runSpatial i)=7291115785 :=
  @append_run_cost 213 221 4 4127428168 3163687617 (by decide) paid4 word8

private theorem fast12 : fastRuns 225 4=true := by decide +kernel

private theorem checked12 : checkRuns 225 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 225 4=3235506509 := by decide +kernel

private theorem valid12 : checkRuns 213 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 213 229,runSpatial i)=10526622294 :=
  @append_run_cost 213 225 4 7291115785 3235506509 (by decide) paid8 word12

private theorem fast16 : fastRuns 229 4=true := by decide +kernel

private theorem checked16 : checkRuns 229 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 229 4=3727037178 := by decide +kernel

private theorem valid16 : checkRuns 213 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 213 233,runSpatial i)=14253659472 :=
  @append_run_cost 213 229 4 10526622294 3727037178 (by decide) paid12 word16

private theorem fast20 : fastRuns 233 4=true := by decide +kernel

private theorem checked20 : checkRuns 233 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 233 4=3796590644 := by decide +kernel

private theorem valid20 : checkRuns 213 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 213 237,runSpatial i)=18050250116 :=
  @append_run_cost 213 233 4 14253659472 3796590644 (by decide) paid16 word20

theorem checked_run_part5 : checkRuns 213 24=true := valid20

theorem paid_run_part5 : (∑ i∈Ico 213 237,runSpatial i)=18050250116 := paid20

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H941Wide
