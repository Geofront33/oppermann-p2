import OppermannP2.HalfGreavesRow37High14

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (269520782490, 248559722784) = (271367172342, 257429283270) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7808 (0,0) = (271367172342, 257429283270) :=
  @joinHigh rowCost 1024 128 7680 (0,0) (269520782490, 248559722784) (271367172342, 257429283270) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (271367172342, 257429283270) = (273337605132, 266664447999) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7936 (0,0) = (273337605132, 266664447999) :=
  @joinHigh rowCost 896 128 7808 (0,0) (271367172342, 257429283270) (273337605132, 266664447999) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (273337605132, 266664447999) = (275422786206, 276295068392) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 8064 (0,0) = (275422786206, 276295068392) :=
  @joinHigh rowCost 768 128 7936 (0,0) (273337605132, 266664447999) (275422786206, 276295068392) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (275422786206, 276295068392) = (277614207826, 286353930868) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 8192 (0,0) = (277614207826, 286353930868) :=
  @joinHigh rowCost 640 128 8064 (0,0) (275422786206, 276295068392) (277614207826, 286353930868) throughHigh768 high640

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
