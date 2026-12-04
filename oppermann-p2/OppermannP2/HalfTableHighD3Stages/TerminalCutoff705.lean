import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride728From664
import NoPsiA8Replay.Join512
import NoPsiA8Replay.Batch672_704

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 704 through 705
end OppermannP2.TailA8Repriced.NoFinitePsi.Block512

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint705 : type_of% (Block512.at705 joined512) := Block512.at705 joined512
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff705

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 704, 1, 1, HighQuarterStride728From664.row40

theorem replay_checked : runQuarter4 7229 664 41 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 40 1 _ _ _ (HighQuarterStride728From664.checked40) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 705) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=41) large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint705

end OppermannP2.HalfTable.Packed.TerminalCutoff705
