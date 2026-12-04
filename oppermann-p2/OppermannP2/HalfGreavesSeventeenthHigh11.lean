import OppermannP2.HalfGreavesSeventeenthHigh10

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (325068358757, 266990144741) = (326575194567, 279288098459) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5760 (0,0) = (326575194567, 279288098459) :=
  @joinHigh rowCost 512 128 5632 (0,0) (325068358757, 266990144741) (326575194567, 279288098459) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (326575194567, 279288098459) = (327985244699, 292118571910) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5888 (0,0) = (327985244699, 292118571910) :=
  @joinHigh rowCost 384 128 5760 (0,0) (326575194567, 279288098459) (327985244699, 292118571910) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (327985244699, 292118571910) = (329707759345, 305548462607) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6016 (0,0) = (329707759345, 305548462607) :=
  @joinHigh rowCost 256 128 5888 (0,0) (327985244699, 292118571910) (329707759345, 305548462607) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (329707759345, 305548462607) = (330838963956, 319599152650) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6144 (0,0) = (330838963956, 319599152650) :=
  @joinHigh rowCost 128 128 6016 (0,0) (329707759345, 305548462607) (330838963956, 319599152650) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Seventeenth
