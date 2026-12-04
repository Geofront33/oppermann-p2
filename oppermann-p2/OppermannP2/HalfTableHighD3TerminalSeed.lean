import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride792From664

/-! The physical cutoff for the first band in the terminal D9 table. -/

namespace OppermannP2.HalfTable.Packed.HighD3TerminalSeed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 16000

checkPackedQuarterStrideStage% 7229, 736, 6, 6, HighQuarterStride792From664.row8

theorem replay_checked : runQuarter4 7229 664 78 HighQuarterSeed664.output=some output := by
  have base : runQuarter4 7229 664 72 HighQuarterSeed664.output=some HighQuarterStride792From664.row8 :=
    runQuarter4_join 7229 664 64 8 _ _ _ HighQuarterStride728From664.joined
      HighQuarterStride792From664.checked8
  exact runQuarter4_join 7229 664 72 6 _ _ _ base checked

theorem table_sound {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 742) (expandQuarter output) :=
  HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a) (len:=78) large master height replay_checked

#print axioms table_sound

end OppermannP2.HalfTable.Packed.HighD3TerminalSeed
