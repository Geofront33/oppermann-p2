import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter536
import NoPsiA8Replay.Join512
import NoPsiA8Replay.Batch512_544

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 544 through 552
end OppermannP2.TailA8Repriced.NoFinitePsi.Block512

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint552 : type_of% (Block512.at552 joined512) := Block512.at552 joined512
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff552

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev output := MiddleQuarter536.row16

theorem replay_checked : runQuarter4 7229 536 16 MiddleQuarter536.Seed.output=some output :=
  MiddleQuarter536.checked16

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 552) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=464) large master height (runQuarter4_join 7229 88 448 16 _ _ _ MiddleQuarter536.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint552

end OppermannP2.HalfTable.Packed.TerminalCutoff552
