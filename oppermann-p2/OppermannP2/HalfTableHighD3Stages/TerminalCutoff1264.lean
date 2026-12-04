import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1304From664
import NoPsiA8Replay.Join1024
import NoPsiA8Replay.Batch1248_1280

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/


namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint1264 : type_of% (Block1024.at1264 joined1024) := Block1024.at1264 joined1024
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff1264

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev output := HighQuarterStride1304From664.row24

theorem replay_checked : runQuarter4 7229 664 600 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 576 24 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked24

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1264) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=600)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint1264

end OppermannP2.HalfTable.Packed.TerminalCutoff1264
