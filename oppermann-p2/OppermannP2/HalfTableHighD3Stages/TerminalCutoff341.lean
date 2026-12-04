import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter280
import NoPsiA8Replay.Join256
import NoPsiA8Replay.Batch320_352

/-! Reuse the checked cutoff 336 cofactor row and advance to 341. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block256
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 336 through 341
end OppermannP2.TailA8Repriced.NoFinitePsi.Block256

namespace OppermannP2.TailA8Repriced.NoFinitePsi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminalCheckpoint341 : type_of% (Block256.at341 joined256) := Block256.at341 joined256

end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff341

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 336, 5, 5, MiddleQuarter280.row56

theorem replay_checked : runQuarter4 7229 280 61 MiddleQuarter280.Seed.output=some output :=
  runQuarter4_join 7229 280 56 5 _ _ _ MiddleQuarter280.checked56 checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 341) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=253) large master height
    (runQuarter4_join 7229 88 192 61 _ _ _ MiddleQuarter280.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint341

end OppermannP2.HalfTable.Packed.TerminalCutoff341
