import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride280
import NoPsiA8Replay.Join256

/-! Read the already checked aligned D3 and A8 states at score 256. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminalCheckpoint256 : type_of% (joined256) := joined256

end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff256

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable abbrev output := HighQuarterStride280.row40

theorem replay_checked : runQuarter4 7229 88 168 HighQuarterSeed.output=some output :=
  runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40

theorem table_sound {n A a : ℕ} (large : 2^48≤n) (master : a≤14432)
    (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 256) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (len:=168) large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint256

end OppermannP2.HalfTable.Packed.TerminalCutoff256
