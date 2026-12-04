import OppermannP2.HalfGreavesInitial52High0

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (236701367382, 14210797311) = (253943519387, 19489299976) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 640 (0,0) = (253943519387, 19489299976) :=
  @joinHigh rowCost 3200 128 512 (0,0) (236701367382, 14210797311) (253943519387, 19489299976) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (253943519387, 19489299976) = (274182652407, 25163077231) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 768 (0,0) = (274182652407, 25163077231) :=
  @joinHigh rowCost 3072 128 640 (0,0) (253943519387, 19489299976) (274182652407, 25163077231) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (274182652407, 25163077231) = (284010595441, 31253517154) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 896 (0,0) = (284010595441, 31253517154) :=
  @joinHigh rowCost 2944 128 768 (0,0) (274182652407, 25163077231) (284010595441, 31253517154) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (284010595441, 31253517154) = (297549122275, 37800633496) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 1024 (0,0) = (297549122275, 37800633496) :=
  @joinHigh rowCost 2816 128 896 (0,0) (284010595441, 31253517154) (297549122275, 37800633496) throughHigh2944 high2816

end OppermannP2.HalfGreaves.Reduced.Initial52
