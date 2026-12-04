import OppermannP2.HalfGreavesFamily9600Column200

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check200 : check 200 = true := by decide +kernel

private theorem check201 : check 201 = true := by decide +kernel

private theorem check202 : check 202 = true := by decide +kernel

private theorem check203 : check 203 = true := by decide +kernel

private theorem column204 : CheckedColumns 200 4 := by
  intro i
  fin_cases i
  · exact check200
  · exact check201
  · exact check202
  · exact check203

theorem through204 : CheckedColumns 0 204 := @joinColumns 0 200 4 through200 column204

end OppermannP2.HalfGreaves.CachedProfile.Family9600
