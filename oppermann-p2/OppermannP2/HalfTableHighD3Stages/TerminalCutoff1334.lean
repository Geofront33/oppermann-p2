import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1368From664
import NoPsiA8Replay.Join1280
import NoPsiA8Replay.Batch1312_1344

/-! Checked cofactor and Rosser cutoffs for a terminal D9 band. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1280
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsi 1328 through 1334
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1280

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem terminalCheckpoint1334 : type_of% (Block1280.at1334 joined1280) := Block1280.at1334 joined1280
end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.HalfTable.Packed.TerminalCutoff1334

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

checkPackedQuarterStrideStage% 7229, 1328, 6, 6, HighQuarterStride1368From664.row24

theorem replay_checked : runQuarter4 7229 664 670 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 664 6 _ _ _ (runQuarter4_join 7229 664 640 24 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked24) checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1334) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=670)
    large master height replay_checked

#print axioms table_sound
#print axioms TailA8Repriced.NoFinitePsi.terminalCheckpoint1334

end OppermannP2.HalfTable.Packed.TerminalCutoff1334
