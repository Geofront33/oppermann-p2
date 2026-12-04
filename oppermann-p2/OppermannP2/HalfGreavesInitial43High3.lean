import OppermannP2.HalfGreavesInitial43High2

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (401431452726, 102562115775) = (410904280368, 115880454607) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1664 (0,0) = (410904280368, 115880454607) :=
  @joinHigh rowCost 1024 128 1536 (0,0) (401431452726, 102562115775) (410904280368, 115880454607) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (410904280368, 115880454607) = (420049465277, 129972329999) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 1792 (0,0) = (420049465277, 129972329999) :=
  @joinHigh rowCost 896 128 1664 (0,0) (410904280368, 115880454607) (420049465277, 129972329999) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (420049465277, 129972329999) = (427776639722, 144848065642) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 1920 (0,0) = (427776639722, 144848065642) :=
  @joinHigh rowCost 768 128 1792 (0,0) (420049465277, 129972329999) (427776639722, 144848065642) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (427776639722, 144848065642) = (434951958690, 160542378368) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2048 (0,0) = (434951958690, 160542378368) :=
  @joinHigh rowCost 640 128 1920 (0,0) (427776639722, 144848065642) (434951958690, 160542378368) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Initial43
