import OppermannP2.HalfGreavesInitial50High2

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (345231049344, 73727084808) = (353377681116, 83042204552) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1664 (0,0) = (353377681116, 83042204552) :=
  @joinHigh rowCost 1920 128 1536 (0,0) (345231049344, 73727084808) (353377681116, 83042204552) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (353377681116, 83042204552) = (361242540138, 92836332174) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1792 (0,0) = (361242540138, 92836332174) :=
  @joinHigh rowCost 1792 128 1664 (0,0) (353377681116, 83042204552) (361242540138, 92836332174) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (361242540138, 92836332174) = (367887910161, 103106113766) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1920 (0,0) = (367887910161, 103106113766) :=
  @joinHigh rowCost 1664 128 1792 (0,0) (361242540138, 92836332174) (367887910161, 103106113766) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (367887910161, 103106113766) = (374058684474, 113863826938) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 2048 (0,0) = (374058684474, 113863826938) :=
  @joinHigh rowCost 1536 128 1920 (0,0) (367887910161, 103106113766) (374058684474, 113863826938) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Initial50
