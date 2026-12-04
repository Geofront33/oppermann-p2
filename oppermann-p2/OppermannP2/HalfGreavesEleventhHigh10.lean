import OppermannP2.HalfGreavesEleventhHigh9

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (347427642696, 281878650906) = (349561236603, 296104110642) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5248 (0,0) = (349561236603, 296104110642) :=
  @joinHigh rowCost 256 128 5120 (0,0) (347427642696, 281878650906) (349561236603, 296104110642) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (349561236603, 296104110642) = (351837031171, 311023357348) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5376 (0,0) = (351837031171, 311023357348) :=
  @joinHigh rowCost 128 128 5248 (0,0) (349561236603, 296104110642) (351837031171, 311023357348) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (351837031171, 311023357348) = (355008702708, 326734207870) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5504 (0,0) = (355008702708, 326734207870) :=
  @joinHigh rowCost 0 128 5376 (0,0) (351837031171, 311023357348) (355008702708, 326734207870) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Eleventh
