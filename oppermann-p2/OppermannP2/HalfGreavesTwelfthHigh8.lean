import OppermannP2.HalfGreavesTwelfthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (325645993471, 180643481970) = (327403093907, 190392683778) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4224 (0,0) = (327403093907, 190392683778) :=
  @joinHigh rowCost 1408 128 4096 (0,0) (325645993471, 180643481970) (327403093907, 190392683778) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (327403093907, 190392683778) = (329901755652, 200504524118) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4352 (0,0) = (329901755652, 200504524118) :=
  @joinHigh rowCost 1280 128 4224 (0,0) (327403093907, 190392683778) (329901755652, 200504524118) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (329901755652, 200504524118) = (331995346817, 211016917913) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4480 (0,0) = (331995346817, 211016917913) :=
  @joinHigh rowCost 1152 128 4352 (0,0) (329901755652, 200504524118) (331995346817, 211016917913) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (331995346817, 211016917913) = (334115845479, 221936335905) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4608 (0,0) = (334115845479, 221936335905) :=
  @joinHigh rowCost 1024 128 4480 (0,0) (331995346817, 211016917913) (334115845479, 221936335905) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Twelfth
