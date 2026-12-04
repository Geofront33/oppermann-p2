import OppermannP2.HalfGreavesInitial47High1

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (329203284220, 46774359210) = (337800271802, 55419781620) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1152 (0,0) = (337800271802, 55419781620) :=
  @joinHigh rowCost 2048 128 1024 (0,0) (329203284220, 46774359210) (337800271802, 55419781620) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (337800271802, 55419781620) = (346176062246, 64530473310) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1280 (0,0) = (346176062246, 64530473310) :=
  @joinHigh rowCost 1920 128 1152 (0,0) (337800271802, 55419781620) (346176062246, 64530473310) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (346176062246, 64530473310) = (357393448118, 74161056106) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1408 (0,0) = (357393448118, 74161056106) :=
  @joinHigh rowCost 1792 128 1280 (0,0) (346176062246, 64530473310) (357393448118, 74161056106) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (357393448118, 74161056106) = (367267073770, 84363203306) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1536 (0,0) = (367267073770, 84363203306) :=
  @joinHigh rowCost 1664 128 1408 (0,0) (357393448118, 74161056106) (367267073770, 84363203306) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Initial47
