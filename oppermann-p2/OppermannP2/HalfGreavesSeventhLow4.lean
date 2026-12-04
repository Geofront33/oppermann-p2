import OppermannP2.HalfGreavesSeventhLow3

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 9396479015 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 223517372677 :=
  @joinLow rowCost 1536 0 1024 64 214120893662 9396479015 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 9098757923 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 232616130600 :=
  @joinLow rowCost 1536 0 1088 64 223517372677 9098757923 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8826857283 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 241442987883 :=
  @joinLow rowCost 1536 0 1152 64 232616130600 8826857283 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8573683188 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 250016671071 :=
  @joinLow rowCost 1536 0 1216 64 241442987883 8573683188 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Seventh
