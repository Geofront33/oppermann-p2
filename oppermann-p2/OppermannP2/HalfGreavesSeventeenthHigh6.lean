import OppermannP2.HalfGreavesSeventeenthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (286879721170, 96155514156) = (289012187161, 102348597399) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3200 (0,0) = (289012187161, 102348597399) :=
  @joinHigh rowCost 3072 128 3072 (0,0) (286879721170, 96155514156) (289012187161, 102348597399) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (289012187161, 102348597399) = (291047202343, 108723572401) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3328 (0,0) = (291047202343, 108723572401) :=
  @joinHigh rowCost 2944 128 3200 (0,0) (289012187161, 102348597399) (291047202343, 108723572401) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (291047202343, 108723572401) = (292991877255, 115286688630) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3456 (0,0) = (292991877255, 115286688630) :=
  @joinHigh rowCost 2816 128 3328 (0,0) (291047202343, 108723572401) (292991877255, 115286688630) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (292991877255, 115286688630) = (294849120087, 122044279835) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3584 (0,0) = (294849120087, 122044279835) :=
  @joinHigh rowCost 2688 128 3456 (0,0) (292991877255, 115286688630) (294849120087, 122044279835) throughHigh2816 high2688

end OppermannP2.HalfGreaves.Reduced.Seventeenth
