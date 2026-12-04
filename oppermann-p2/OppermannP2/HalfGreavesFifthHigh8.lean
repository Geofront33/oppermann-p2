import OppermannP2.HalfGreavesFifthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (376228336357, 241752480103) = (379468331682, 256000049390) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4224 (0,0) = (379468331682, 256000049390) :=
  @joinHigh rowCost 512 128 4096 (0,0) (376228336357, 241752480103) (379468331682, 256000049390) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (379468331682, 256000049390) = (382027704529, 270931212624) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4352 (0,0) = (382027704529, 270931212624) :=
  @joinHigh rowCost 384 128 4224 (0,0) (379468331682, 256000049390) (382027704529, 270931212624) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (382027704529, 270931212624) = (384554929485, 286564776688) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4480 (0,0) = (384554929485, 286564776688) :=
  @joinHigh rowCost 256 128 4352 (0,0) (382027704529, 270931212624) (384554929485, 286564776688) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (384554929485, 286564776688) = (387506109870, 303002976932) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 4608 (0,0) = (387506109870, 303002976932) :=
  @joinHigh rowCost 128 128 4480 (0,0) (384554929485, 286564776688) (387506109870, 303002976932) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Fifth
