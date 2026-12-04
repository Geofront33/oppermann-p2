import OppermannP2.Analytic.D9RunTableFast956Wide

namespace OppermannP2.D9Terminal.H956Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 237 4=true := by decide +kernel

private theorem checked0 : checkRuns 237 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 237 4=2465316363 := by decide +kernel

private theorem valid0 : checkRuns 237 4=true := checked0

private theorem paid0 : (∑ i∈Ico 237 241,runSpatial i)=2465316363 :=
  @append_run_cost 237 237 4 0 2465316363 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 241 4=true := by decide +kernel

private theorem checked4 : checkRuns 241 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 241 4=2464134573 := by decide +kernel

private theorem valid4 : checkRuns 237 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 237 245,runSpatial i)=4929450936 :=
  @append_run_cost 237 241 4 2465316363 2464134573 (by decide) paid0 word4

private theorem fast8 : fastRuns 245 4=true := by decide +kernel

private theorem checked8 : checkRuns 245 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 245 4=2446259982 := by decide +kernel

private theorem valid8 : checkRuns 237 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 237 249,runSpatial i)=7375710918 :=
  @append_run_cost 237 245 4 4929450936 2446259982 (by decide) paid4 word8

private theorem fast12 : fastRuns 249 4=true := by decide +kernel

private theorem checked12 : checkRuns 249 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 249 4=2439309084 := by decide +kernel

private theorem valid12 : checkRuns 237 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 237 253,runSpatial i)=9815020002 :=
  @append_run_cost 237 249 4 7375710918 2439309084 (by decide) paid8 word12

private theorem fast16 : fastRuns 253 4=true := by decide +kernel

private theorem checked16 : checkRuns 253 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 253 4=2722342160 := by decide +kernel

private theorem valid16 : checkRuns 237 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 237 257,runSpatial i)=12537362162 :=
  @append_run_cost 237 253 4 9815020002 2722342160 (by decide) paid12 word16

private theorem fast20 : fastRuns 257 4=true := by decide +kernel

private theorem checked20 : checkRuns 257 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 257 4=2558131893 := by decide +kernel

private theorem valid20 : checkRuns 237 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 237 261,runSpatial i)=15095494055 :=
  @append_run_cost 237 257 4 12537362162 2558131893 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 237 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 237 261,runSpatial i)=15095494055 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H956Wide
