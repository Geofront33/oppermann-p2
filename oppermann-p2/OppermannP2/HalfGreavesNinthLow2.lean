import OppermannP2.HalfGreavesNinthLow1

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 12017327460 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 138935912964 :=
  @joinLow rowCost 1536 0 512 64 126918585504 12017327460 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11542964149 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150478877113 :=
  @joinLow rowCost 1536 0 576 64 138935912964 11542964149 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 11118132705 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161597009818 :=
  @joinLow rowCost 1536 0 640 64 150478877113 11118132705 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10736012673 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172333022491 :=
  @joinLow rowCost 1536 0 704 64 161597009818 10736012673 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Ninth
