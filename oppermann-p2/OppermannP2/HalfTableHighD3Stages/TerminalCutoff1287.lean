import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1304From664
import NoPsiA8Replay.Join1280

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1280
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 1280 through 1287
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1280

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint1287 : type_of% (Block1280.at1287 joined1280) := Block1280.at1287 joined1280
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff1287

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 1280, 7, 7, HighQuarterStride1304From664.row40

theorem replay_checked : runQuarter4 7229 664 623 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 616 7 _ _ _ (runQuarter4_join 7229 664 576 40 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked40) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1287) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=623)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint1287

end OppermannP2.HalfTable.Packed.TerminalCutoff1287
