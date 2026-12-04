import OppermannP2.HalfGreavesSixthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (342214136592, 141758279957) = (345751363315, 151446469743) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3200 (0,0) = (345751363315, 151446469743) :=
  @joinHigh rowCost 1664 128 3072 (0,0) (342214136592, 141758279957) (345751363315, 151446469743) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (345751363315, 151446469743) = (350302883337, 161536143524) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3328 (0,0) = (350302883337, 161536143524) :=
  @joinHigh rowCost 1536 128 3200 (0,0) (345751363315, 151446469743) (350302883337, 161536143524) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (350302883337, 161536143524) = (353296418783, 172035277811) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3456 (0,0) = (353296418783, 172035277811) :=
  @joinHigh rowCost 1408 128 3328 (0,0) (350302883337, 161536143524) (353296418783, 172035277811) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (353296418783, 172035277811) = (357324719494, 182961648787) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3584 (0,0) = (357324719494, 182961648787) :=
  @joinHigh rowCost 1280 128 3456 (0,0) (353296418783, 172035277811) (357324719494, 182961648787) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Sixth
