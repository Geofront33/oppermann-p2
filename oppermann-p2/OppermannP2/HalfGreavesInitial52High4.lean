import OppermannP2.HalfGreavesInitial52High3

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (359671811994, 104276323353) = (364986725399, 114484644281) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 2176 (0,0) = (364986725399, 114484644281) :=
  @joinHigh rowCost 1664 128 2048 (0,0) (359671811994, 104276323353) (364986725399, 114484644281) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (364986725399, 114484644281) = (369829118391, 125136579848) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 2304 (0,0) = (369829118391, 125136579848) :=
  @joinHigh rowCost 1536 128 2176 (0,0) (364986725399, 114484644281) (369829118391, 125136579848) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (369829118391, 125136579848) = (374284891876, 136245295452) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 2432 (0,0) = (374284891876, 136245295452) :=
  @joinHigh rowCost 1408 128 2304 (0,0) (369829118391, 125136579848) (374284891876, 136245295452) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (374284891876, 136245295452) = (378299144504, 147826195742) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2560 (0,0) = (378299144504, 147826195742) :=
  @joinHigh rowCost 1280 128 2432 (0,0) (374284891876, 136245295452) (378299144504, 147826195742) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Initial52
