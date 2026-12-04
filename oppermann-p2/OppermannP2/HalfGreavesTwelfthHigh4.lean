import OppermannP2.HalfGreavesTwelfthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (283377791268, 61679092759) = (287565298799, 67446825715) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2176 (0,0) = (287565298799, 67446825715) :=
  @joinHigh rowCost 3456 128 2048 (0,0) (283377791268, 61679092759) (287565298799, 67446825715) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (287565298799, 67446825715) = (291380517521, 73416244907) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2304 (0,0) = (291380517521, 73416244907) :=
  @joinHigh rowCost 3328 128 2176 (0,0) (287565298799, 67446825715) (291380517521, 73416244907) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (291380517521, 73416244907) = (294891126933, 79588437421) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2432 (0,0) = (294891126933, 79588437421) :=
  @joinHigh rowCost 3200 128 2304 (0,0) (291380517521, 73416244907) (294891126933, 79588437421) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (294891126933, 79588437421) = (298053871427, 85965127689) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2560 (0,0) = (298053871427, 85965127689) :=
  @joinHigh rowCost 3072 128 2432 (0,0) (294891126933, 79588437421) (298053871427, 85965127689) throughHigh3200 high3072

end OppermannP2.HalfGreaves.Reduced.Twelfth
