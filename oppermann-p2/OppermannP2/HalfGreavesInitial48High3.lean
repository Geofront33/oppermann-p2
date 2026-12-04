import OppermannP2.HalfGreavesInitial48High2

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (359615676400, 80574373717) = (368101751163, 90824445401) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1664 (0,0) = (368101751163, 90824445401) :=
  @joinHigh rowCost 1664 128 1536 (0,0) (359615676400, 80574373717) (368101751163, 90824445401) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (368101751163, 90824445401) = (376294312644, 101618273501) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1792 (0,0) = (376294312644, 101618273501) :=
  @joinHigh rowCost 1536 128 1664 (0,0) (368101751163, 90824445401) (376294312644, 101618273501) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (376294312644, 101618273501) = (383216573084, 112954826660) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1920 (0,0) = (383216573084, 112954826660) :=
  @joinHigh rowCost 1408 128 1792 (0,0) (376294312644, 101618273501) (383216573084, 112954826660) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (383216573084, 112954826660) = (389644462993, 124850592709) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2048 (0,0) = (389644462993, 124850592709) :=
  @joinHigh rowCost 1280 128 1920 (0,0) (383216573084, 112954826660) (389644462993, 124850592709) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Initial48
