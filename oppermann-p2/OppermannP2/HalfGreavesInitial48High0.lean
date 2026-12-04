import OppermannP2.HalfGreavesInitial48Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (0, 0) = (188281461329, 2539411842) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 128 (0,0) = (188281461329, 2539411842) :=
  high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (188281461329, 2539411842) = (199854895389, 6801350972) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 256 (0,0) = (199854895389, 6801350972) :=
  @joinHigh rowCost 3072 128 128 (0,0) (188281461329, 2539411842) (199854895389, 6801350972) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (199854895389, 6801350972) = (219523630101, 11440247062) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 384 (0,0) = (219523630101, 11440247062) :=
  @joinHigh rowCost 2944 128 256 (0,0) (199854895389, 6801350972) (219523630101, 11440247062) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (219523630101, 11440247062) = (256426481330, 16742918332) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 512 (0,0) = (256426481330, 16742918332) :=
  @joinHigh rowCost 2816 128 384 (0,0) (219523630101, 11440247062) (256426481330, 16742918332) throughHigh2944 high2816

end OppermannP2.HalfGreaves.Reduced.Initial48
