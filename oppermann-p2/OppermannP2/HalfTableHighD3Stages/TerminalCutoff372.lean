import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344
import NoPsiA8Replay.Join256
import NoPsiA8Replay.Batch352_384

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block256
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 368 through 372
end OppermannP2.TailA8Repriced.NoFinitePsi.Block256

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint372 : type_of% (Block256.at372 joined256) := Block256.at372 joined256
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff372

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 368, 4, 4, MiddleQuarter344.row24

theorem replay_checked : runQuarter4 7229 344 28 MiddleQuarter344.Seed.output=some output :=
  runQuarter4_join 7229 344 24 4 _ _ _ (MiddleQuarter344.checked24) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 372) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=284) large master height (runQuarter4_join 7229 88 256 28 _ _ _ MiddleQuarter344.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint372

end OppermannP2.HalfTable.Packed.TerminalCutoff372
