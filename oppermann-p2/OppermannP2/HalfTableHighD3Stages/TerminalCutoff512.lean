import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter472
import NoPsiA8Replay.Join512

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/


namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint512 : type_of% (joined512) := joined512
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff512

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev output := MiddleQuarter472.row40

theorem replay_checked : runQuarter4 7229 472 40 MiddleQuarter472.Seed.output=some output :=
  MiddleQuarter472.checked40

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 512) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_from88 (n:=n) (A:=A) (a:=a) (len:=424) large master height (runQuarter4_join 7229 88 384 40 _ _ _ MiddleQuarter472.seed_checked replay_checked)

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint512

end OppermannP2.HalfTable.Packed.TerminalCutoff512
