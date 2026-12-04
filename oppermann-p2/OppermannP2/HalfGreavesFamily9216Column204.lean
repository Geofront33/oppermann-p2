import OppermannP2.HalfGreavesFamily9216Column200

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check200 : checkBound bounds 10 17 20 200 = true := by
  decide +kernel

private theorem check201 : checkBound bounds 10 17 20 201 = true := by
  decide +kernel

private theorem check202 : checkBound bounds 10 17 20 202 = true := by
  decide +kernel

private theorem check203 : checkBound bounds 10 17 20 203 = true := by
  decide +kernel

private theorem column204 : CheckedColumns 200 4 := by
  intro i
  fin_cases i
  · exact check200
  · exact check201
  · exact check202
  · exact check203

theorem through204 : CheckedColumns 0 204 :=
  @joinColumns 0 200 4 through200 column204

end OppermannP2.HalfGreaves.FullExact.Family9216
