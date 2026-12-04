import OppermannP2.Analytic.D9RunTableFast941Wide

namespace OppermannP2.D9Terminal.H941Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 357 4=true := by decide +kernel

private theorem checked0 : checkRuns 357 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 357 4=2353259829 := by decide +kernel

private theorem valid0 : checkRuns 357 4=true := checked0

private theorem paid0 : (∑ i∈Ico 357 361,runSpatial i)=2353259829 :=
  @append_run_cost 357 357 4 0 2353259829 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 361 4=true := by decide +kernel

private theorem checked4 : checkRuns 361 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 361 4=2401248555 := by decide +kernel

private theorem valid4 : checkRuns 357 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 357 365,runSpatial i)=4754508384 :=
  @append_run_cost 357 361 4 2353259829 2401248555 (by decide) paid0 word4

private theorem fast8 : fastRuns 365 4=true := by decide +kernel

private theorem checked8 : checkRuns 365 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 365 4=2097283869 := by decide +kernel

private theorem valid8 : checkRuns 357 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 357 369,runSpatial i)=6851792253 :=
  @append_run_cost 357 365 4 4754508384 2097283869 (by decide) paid4 word8

private theorem fast12 : fastRuns 369 4=true := by decide +kernel

private theorem checked12 : checkRuns 369 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 369 4=1668205594 := by decide +kernel

private theorem valid12 : checkRuns 357 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 357 373,runSpatial i)=8519997847 :=
  @append_run_cost 357 369 4 6851792253 1668205594 (by decide) paid8 word12

private theorem fast16 : fastRuns 373 4=true := by decide +kernel

private theorem checked16 : checkRuns 373 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 373 4=1952589418 := by decide +kernel

private theorem valid16 : checkRuns 357 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 357 377,runSpatial i)=10472587265 :=
  @append_run_cost 357 373 4 8519997847 1952589418 (by decide) paid12 word16

private theorem fast20 : fastRuns 377 4=true := by decide +kernel

private theorem checked20 : checkRuns 377 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 377 4=2558452767 := by decide +kernel

private theorem valid20 : checkRuns 357 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 357 381,runSpatial i)=13031040032 :=
  @append_run_cost 357 377 4 10472587265 2558452767 (by decide) paid16 word20

theorem checked_run_part11 : checkRuns 357 24=true := valid20

theorem paid_run_part11 : (∑ i∈Ico 357 381,runSpatial i)=13031040032 := paid20

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H941Wide
