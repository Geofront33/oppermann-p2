import OppermannP2.Analytic.D9RunTableFast1026Wide

namespace OppermannP2.D9Terminal.H1026Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 405 4=true := by decide +kernel

private theorem checked0 : checkRuns 405 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 405 4=493993316 := by decide +kernel

private theorem valid0 : checkRuns 405 4=true := checked0

private theorem paid0 : (∑ i∈Ico 405 409,runSpatial i)=493993316 :=
  @append_run_cost 405 405 4 0 493993316 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 409 4=true := by decide +kernel

private theorem checked4 : checkRuns 409 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 409 4=526786620 := by decide +kernel

private theorem valid4 : checkRuns 405 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 405 413,runSpatial i)=1020779936 :=
  @append_run_cost 405 409 4 493993316 526786620 (by decide) paid0 word4

private theorem fast8 : fastRuns 413 4=true := by decide +kernel

private theorem checked8 : checkRuns 413 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 413 4=1571688961 := by decide +kernel

private theorem valid8 : checkRuns 405 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 405 417,runSpatial i)=2592468897 :=
  @append_run_cost 405 413 4 1020779936 1571688961 (by decide) paid4 word8

private theorem fast12 : fastRuns 417 4=true := by decide +kernel

private theorem checked12 : checkRuns 417 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 417 4=1469525503 := by decide +kernel

private theorem valid12 : checkRuns 405 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 405 421,runSpatial i)=4061994400 :=
  @append_run_cost 405 417 4 2592468897 1469525503 (by decide) paid8 word12

private theorem fast16 : fastRuns 421 4=true := by decide +kernel

private theorem checked16 : checkRuns 421 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 421 4=1668693297 := by decide +kernel

private theorem valid16 : checkRuns 405 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 405 425,runSpatial i)=5730687697 :=
  @append_run_cost 405 421 4 4061994400 1668693297 (by decide) paid12 word16

private theorem fast20 : fastRuns 425 4=true := by decide +kernel

private theorem checked20 : checkRuns 425 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 425 4=2323148305 := by decide +kernel

private theorem valid20 : checkRuns 405 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 405 429,runSpatial i)=8053836002 :=
  @append_run_cost 405 425 4 5730687697 2323148305 (by decide) paid16 word20

theorem checked_run_part13 : checkRuns 405 24=true := valid20

theorem paid_run_part13 : (∑ i∈Ico 405 429,runSpatial i)=8053836002 := paid20

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H1026Wide
