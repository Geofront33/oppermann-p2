import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter472
import NoPsiA8Replay.Join256
import NoPsiA8Replay.Batch480_512

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block256
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 496 through 511
end OppermannP2.TailA8Repriced.NoFinitePsi.Block256

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint511 : type_of% (Block256.at511 joined256) := Block256.at511 joined256
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff511

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 504, 7, 7, MiddleQuarter472.row32

theorem replay_checked : runQuarter4 7229 472 39 MiddleQuarter472.Seed.output=some output :=
  runQuarter4_join 7229 472 32 7 _ _ _ (MiddleQuarter472.checked32) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 511) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=423) large master height (runQuarter4_join 7229 88 384 39 _ _ _ MiddleQuarter472.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint511

end OppermannP2.HalfTable.Packed.TerminalCutoff511
