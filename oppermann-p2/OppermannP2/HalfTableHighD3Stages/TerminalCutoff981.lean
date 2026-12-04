import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride984From664
import NoPsiA8Replay.Join768
import NoPsiA8Replay.Batch960_992

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block768
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 976 through 981
end OppermannP2.TailA8Repriced.NoFinitePsi.Block768

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint981 : type_of% (Block768.at981 joined768) := Block768.at981 joined768
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff981

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 976, 5, 5, HighQuarterStride984From664.row56

theorem replay_checked : runQuarter4 7229 664 317 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 312 5 _ _ _ (runQuarter4_join 7229 664 256 56 _ _ _ HighQuarterStride920From664.joined HighQuarterStride984From664.checked56) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 981) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=317)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint981

end OppermannP2.HalfTable.Packed.TerminalCutoff981
