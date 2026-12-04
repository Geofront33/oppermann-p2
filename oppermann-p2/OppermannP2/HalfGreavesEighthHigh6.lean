import OppermannP2.HalfGreavesEighthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (328523551662, 131244245749) = (330965569168, 140038811679) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3200 (0,0) = (330965569168, 140038811679) :=
  @joinHigh rowCost 1920 128 3072 (0,0) (328523551662, 131244245749) (330965569168, 140038811679) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (330965569168, 140038811679) = (333295989780, 149139703161) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3328 (0,0) = (333295989780, 149139703161) :=
  @joinHigh rowCost 1792 128 3200 (0,0) (330965569168, 140038811679) (333295989780, 149139703161) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (333295989780, 149139703161) = (335522956211, 158561416686) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3456 (0,0) = (335522956211, 158561416686) :=
  @joinHigh rowCost 1664 128 3328 (0,0) (333295989780, 149139703161) (335522956211, 158561416686) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (335522956211, 158561416686) = (337649798809, 168319208943) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3584 (0,0) = (337649798809, 168319208943) :=
  @joinHigh rowCost 1536 128 3456 (0,0) (335522956211, 158561416686) (337649798809, 168319208943) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Eighth
