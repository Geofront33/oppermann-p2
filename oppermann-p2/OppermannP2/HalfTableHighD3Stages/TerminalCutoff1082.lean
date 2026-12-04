import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1112From664
import NoPsiA8Replay.Join1024
import NoPsiA8Replay.Batch1056_1088

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1024
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 1072 through 1082
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1024

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint1082 : type_of% (Block1024.at1082 joined1024) := Block1024.at1082 joined1024
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff1082

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 1080, 2, 2, HighQuarterStride1112From664.row32

theorem replay_checked : runQuarter4 7229 664 418 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 416 2 _ _ _ (runQuarter4_join 7229 664 384 32 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked32) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1082) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=418)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint1082

end OppermannP2.HalfTable.Packed.TerminalCutoff1082
