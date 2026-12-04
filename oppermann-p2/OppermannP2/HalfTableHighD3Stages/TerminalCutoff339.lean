import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter280
import NoPsiA8Replay.Join256
import NoPsiA8Replay.Batch320_352

/-! Reuse the checked cutoff 336 cofactor row and advance to 339. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block256
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 336 through 339
end OppermannP2.TailA8Repriced.NoFinitePsi.Block256

namespace OppermannP2.TailA8Repriced.NoFinitePsi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminalCheckpoint339 : type_of% (Block256.at339 joined256) := Block256.at339 joined256

end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff339

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 336, 3, 3, MiddleQuarter280.row56

theorem replay_checked : runQuarter4 7229 280 59 MiddleQuarter280.Seed.output=some output :=
  runQuarter4_join 7229 280 56 3 _ _ _ MiddleQuarter280.checked56 checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 339) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=251) large master height
    (runQuarter4_join 7229 88 192 59 _ _ _ MiddleQuarter280.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint339

end OppermannP2.HalfTable.Packed.TerminalCutoff339
