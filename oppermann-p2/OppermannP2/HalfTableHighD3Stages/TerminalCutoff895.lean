import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride920From664
import NoPsiA8Replay.Join768
import NoPsiA8Replay.Batch864_896

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block768
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 880 through 895
end OppermannP2.TailA8Repriced.NoFinitePsi.Block768

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint895 : type_of% (Block768.at895 joined768) := Block768.at895 joined768
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff895

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 888, 7, 7, HighQuarterStride920From664.row32

theorem replay_checked : runQuarter4 7229 664 231 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 224 7 _ _ _ (runQuarter4_join 7229 664 192 32 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked32) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 895) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=231)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint895

end OppermannP2.HalfTable.Packed.TerminalCutoff895
