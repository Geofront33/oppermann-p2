import OppermannP2.HalfGreavesInitial49High2

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (352276580963, 77036245218) = (360589470527, 86801960218) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1664 (0,0) = (360589470527, 86801960218) :=
  @joinHigh rowCost 1792 128 1536 (0,0) (352276580963, 77036245218) (360589470527, 86801960218) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (360589470527, 86801960218) = (368614836876, 97077571602) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1792 (0,0) = (368614836876, 97077571602) :=
  @joinHigh rowCost 1664 128 1664 (0,0) (360589470527, 86801960218) (368614836876, 97077571602) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (368614836876, 97077571602) = (375395826694, 107860780274) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1920 (0,0) = (375395826694, 107860780274) :=
  @joinHigh rowCost 1536 128 1792 (0,0) (368614836876, 97077571602) (375395826694, 107860780274) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (375395826694, 107860780274) = (381692535177, 119165817634) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 2048 (0,0) = (381692535177, 119165817634) :=
  @joinHigh rowCost 1408 128 1920 (0,0) (375395826694, 107860780274) (381692535177, 119165817634) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Initial49
