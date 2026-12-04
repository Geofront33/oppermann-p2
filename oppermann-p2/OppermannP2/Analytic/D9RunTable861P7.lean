import OppermannP2.Analytic.D9RunTableFast861

namespace OppermannP2.D9Terminal.H861

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 253 4=true := by decide +kernel

private theorem checked0 : checkRuns 253 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 253 4=1615459679 := by decide +kernel

private theorem valid0 : checkRuns 253 4=true := checked0

private theorem paid0 : (∑ i∈Ico 253 257,runSpatial i)=1615459679 :=
  @append_run_cost 253 253 4 0 1615459679 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 257 4=true := by decide +kernel

private theorem checked4 : checkRuns 257 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 257 4=1558297053 := by decide +kernel

private theorem valid4 : checkRuns 253 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 253 261,runSpatial i)=3173756732 :=
  @append_run_cost 253 257 4 1615459679 1558297053 (by decide) paid0 word4

private theorem fast8 : fastRuns 261 4=true := by decide +kernel

private theorem checked8 : checkRuns 261 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 261 4=1498016873 := by decide +kernel

private theorem valid8 : checkRuns 253 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 253 265,runSpatial i)=4671773605 :=
  @append_run_cost 253 261 4 3173756732 1498016873 (by decide) paid4 word8

private theorem fast12 : fastRuns 265 4=true := by decide +kernel

private theorem checked12 : checkRuns 265 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 265 4=1421832129 := by decide +kernel

private theorem valid12 : checkRuns 253 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 253 269,runSpatial i)=6093605734 :=
  @append_run_cost 253 265 4 4671773605 1421832129 (by decide) paid8 word12

private theorem fast16 : fastRuns 269 4=true := by decide +kernel

private theorem checked16 : checkRuns 269 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 269 4=1358161839 := by decide +kernel

private theorem valid16 : checkRuns 253 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 253 273,runSpatial i)=7451767573 :=
  @append_run_cost 253 269 4 6093605734 1358161839 (by decide) paid12 word16

private theorem fast20 : fastRuns 273 4=true := by decide +kernel

private theorem checked20 : checkRuns 273 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 273 4=1477968139 := by decide +kernel

private theorem valid20 : checkRuns 253 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 253 277,runSpatial i)=8929735712 :=
  @append_run_cost 253 273 4 7451767573 1477968139 (by decide) paid16 word20

theorem checked_run_part7 : checkRuns 253 24=true := valid20

theorem paid_run_part7 : (∑ i∈Ico 253 277,runSpatial i)=8929735712 := paid20

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H861
