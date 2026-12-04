import OppermannP2.HalfGreavesFamily9600Column136

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check136 : check 136 = true := by decide +kernel

private theorem check137 : check 137 = true := by decide +kernel

private theorem check138 : check 138 = true := by decide +kernel

private theorem check139 : check 139 = true := by decide +kernel

private theorem column140 : CheckedColumns 136 4 := by
  intro i
  fin_cases i
  · exact check136
  · exact check137
  · exact check138
  · exact check139

theorem through140 : CheckedColumns 0 140 := @joinColumns 0 136 4 through136 column140

end OppermannP2.HalfGreaves.CachedProfile.Family9600
