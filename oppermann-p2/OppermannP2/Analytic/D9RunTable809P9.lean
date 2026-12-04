import OppermannP2.Analytic.D9RunTableFast809

namespace OppermannP2.D9Terminal.H809

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 299 4=true := by decide +kernel

private theorem checked0 : checkRuns 299 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 299 4=2013877721 := by decide +kernel

private theorem valid0 : checkRuns 299 4=true := checked0

private theorem paid0 : (∑ i∈Ico 299 303,runSpatial i)=2013877721 :=
  @append_run_cost 299 299 4 0 2013877721 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 303 4=true := by decide +kernel

private theorem checked4 : checkRuns 303 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 303 4=1803457361 := by decide +kernel

private theorem valid4 : checkRuns 299 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 299 307,runSpatial i)=3817335082 :=
  @append_run_cost 299 303 4 2013877721 1803457361 (by decide) paid0 word4

private theorem fast8 : fastRuns 307 4=true := by decide +kernel

private theorem checked8 : checkRuns 307 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 307 4=1823750183 := by decide +kernel

private theorem valid8 : checkRuns 299 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 299 311,runSpatial i)=5641085265 :=
  @append_run_cost 299 307 4 3817335082 1823750183 (by decide) paid4 word8

private theorem fast12 : fastRuns 311 4=true := by decide +kernel

private theorem checked12 : checkRuns 311 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 311 4=1542778681 := by decide +kernel

private theorem valid12 : checkRuns 299 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 299 315,runSpatial i)=7183863946 :=
  @append_run_cost 299 311 4 5641085265 1542778681 (by decide) paid8 word12

private theorem fast16 : fastRuns 315 4=true := by decide +kernel

private theorem checked16 : checkRuns 315 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 315 4=1593543065 := by decide +kernel

private theorem valid16 : checkRuns 299 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 299 319,runSpatial i)=8777407011 :=
  @append_run_cost 299 315 4 7183863946 1593543065 (by decide) paid12 word16

private theorem fast20 : fastRuns 319 4=true := by decide +kernel

private theorem checked20 : checkRuns 319 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 319 4=1643045958 := by decide +kernel

private theorem valid20 : checkRuns 299 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 299 323,runSpatial i)=10420452969 :=
  @append_run_cost 299 319 4 8777407011 1643045958 (by decide) paid16 word20

theorem checked_run_part9 : checkRuns 299 24=true := valid20

theorem paid_run_part9 : (∑ i∈Ico 299 323,runSpatial i)=10420452969 := paid20

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H809
