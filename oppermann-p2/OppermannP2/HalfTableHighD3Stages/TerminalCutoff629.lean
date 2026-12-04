import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter600
import NoPsiA8Replay.Join512
import NoPsiA8Replay.Batch608_640

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 624 through 629
end OppermannP2.TailA8Repriced.NoFinitePsi.Block512

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint629 : type_of% (Block512.at629 joined512) := Block512.at629 joined512
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff629

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 624, 5, 5, MiddleQuarter600.row24

theorem replay_checked : runQuarter4 7229 600 29 MiddleQuarter600.Seed.output=some output :=
  runQuarter4_join 7229 600 24 5 _ _ _ (MiddleQuarter600.checked24) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 629) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=541) large master height (runQuarter4_join 7229 88 512 29 _ _ _ MiddleQuarter600.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint629

end OppermannP2.HalfTable.Packed.TerminalCutoff629
