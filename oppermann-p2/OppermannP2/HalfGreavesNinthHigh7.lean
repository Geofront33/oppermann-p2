import OppermannP2.HalfGreavesNinthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (332290278193, 161956132852) = (334286840951, 171618390521) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3712 (0,0) = (334286840951, 171618390521) :=
  @joinHigh rowCost 1536 128 3584 (0,0) (332290278193, 161956132852) (334286840951, 171618390521) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (334286840951, 171618390521) = (336195859088, 181627416011) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3840 (0,0) = (336195859088, 181627416011) :=
  @joinHigh rowCost 1408 128 3712 (0,0) (334286840951, 171618390521) (336195859088, 181627416011) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (336195859088, 181627416011) = (338187262156, 192002723250) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3968 (0,0) = (338187262156, 192002723250) :=
  @joinHigh rowCost 1280 128 3840 (0,0) (336195859088, 181627416011) (338187262156, 192002723250) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (338187262156, 192002723250) = (341152945541, 202785026641) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4096 (0,0) = (341152945541, 202785026641) :=
  @joinHigh rowCost 1152 128 3968 (0,0) (338187262156, 192002723250) (341152945541, 202785026641) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Ninth
