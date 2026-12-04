import OppermannP2.HalfGreavesInitial43High0

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (286243514043, 20986863795) = (307094488561, 28862861928) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 640 (0,0) = (307094488561, 28862861928) :=
  @joinHigh rowCost 2048 128 512 (0,0) (286243514043, 20986863795) (307094488561, 28862861928) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (307094488561, 28862861928) = (331569719189, 37371575792) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 768 (0,0) = (331569719189, 37371575792) :=
  @joinHigh rowCost 1920 128 640 (0,0) (307094488561, 28862861928) (331569719189, 37371575792) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (331569719189, 37371575792) = (343454673556, 46553380960) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 896 (0,0) = (343454673556, 46553380960) :=
  @joinHigh rowCost 1792 128 768 (0,0) (331569719189, 37371575792) (343454673556, 46553380960) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (343454673556, 46553380960) = (359826845542, 56478701966) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1024 (0,0) = (359826845542, 56478701966) :=
  @joinHigh rowCost 1664 128 896 (0,0) (343454673556, 46553380960) (359826845542, 56478701966) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Initial43
