import OppermannP2.HalfGreavesTwelfthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (317186174639, 144926310391) = (319091984544, 153411351410) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3712 (0,0) = (319091984544, 153411351410) :=
  @joinHigh rowCost 1920 128 3584 (0,0) (317186174639, 144926310391) (319091984544, 153411351410) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (319091984544, 153411351410) = (320914229130, 162179958224) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3840 (0,0) = (320914229130, 162179958224) :=
  @joinHigh rowCost 1792 128 3712 (0,0) (319091984544, 153411351410) (320914229130, 162179958224) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (320914229130, 162179958224) = (322815113876, 171246508688) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3968 (0,0) = (322815113876, 171246508688) :=
  @joinHigh rowCost 1664 128 3840 (0,0) (320914229130, 162179958224) (322815113876, 171246508688) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (322815113876, 171246508688) = (325645993471, 180643481970) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4096 (0,0) = (325645993471, 180643481970) :=
  @joinHigh rowCost 1536 128 3968 (0,0) (322815113876, 171246508688) (325645993471, 180643481970) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Twelfth
