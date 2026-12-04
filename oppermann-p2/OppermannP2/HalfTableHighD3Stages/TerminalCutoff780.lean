import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride792From664
import NoPsiA8Replay.Join768

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block768
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 768 through 780
end OppermannP2.TailA8Repriced.NoFinitePsi.Block768

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint780 : type_of% (Block768.at780 joined768) := Block768.at780 joined768
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff780

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 776, 4, 4, HighQuarterStride792From664.row48

theorem replay_checked : runQuarter4 7229 664 116 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 112 4 _ _ _ (runQuarter4_join 7229 664 64 48 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked48) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 780) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=116)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint780

end OppermannP2.HalfTable.Packed.TerminalCutoff780
