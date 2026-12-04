import OppermannP2.HalfGreavesInitial51High2

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (338461813082, 70627474390) = (346448706977, 79522674820) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1664 (0,0) = (346448706977, 79522674820) :=
  @joinHigh rowCost 2048 128 1536 (0,0) (338461813082, 70627474390) (346448706977, 79522674820) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (346448706977, 79522674820) = (354159353077, 88868635116) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1792 (0,0) = (354159353077, 88868635116) :=
  @joinHigh rowCost 1920 128 1664 (0,0) (346448706977, 79522674820) (354159353077, 88868635116) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (354159353077, 88868635116) = (360674421726, 98661125363) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1920 (0,0) = (360674421726, 98661125363) :=
  @joinHigh rowCost 1792 128 1792 (0,0) (354159353077, 88868635116) (360674421726, 98661125363) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (360674421726, 98661125363) = (366724200464, 108910726556) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 2048 (0,0) = (366724200464, 108910726556) :=
  @joinHigh rowCost 1664 128 1920 (0,0) (360674421726, 98661125363) (366724200464, 108910726556) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Initial51
