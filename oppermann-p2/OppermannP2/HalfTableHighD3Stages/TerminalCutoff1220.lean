import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1240From664
import NoPsiA8Replay.Join1024
import NoPsiA8Replay.Batch1184_1216

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1024
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 1216 through 1220
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1024

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint1220 : type_of% (Block1024.at1220 joined1024) := Block1024.at1220 joined1024
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff1220

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 1216, 4, 4, HighQuarterStride1240From664.row40

theorem replay_checked : runQuarter4 7229 664 556 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 552 4 _ _ _ (runQuarter4_join 7229 664 512 40 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked40) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1220) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=556)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint1220

end OppermannP2.HalfTable.Packed.TerminalCutoff1220
