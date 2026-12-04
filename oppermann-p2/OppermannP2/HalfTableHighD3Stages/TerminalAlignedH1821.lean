import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride728From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride792From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride856From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride920From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride984From664

/-! Reuse the checked cofactor rows at the aligned right sides of the rectangles. -/

namespace OppermannP2.HalfTable.Packed.TerminalAlignedH1821

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

noncomputable def rows : Fin 31 → Rows := ![
  HighQuarterStride728From664.row56,
  HighQuarterStride728From664.output,
  HighQuarterStride792From664.row8,
  HighQuarterStride792From664.row16,
  HighQuarterStride792From664.row24,
  HighQuarterStride792From664.row32,
  HighQuarterStride792From664.row40,
  HighQuarterStride792From664.row48,
  HighQuarterStride792From664.row56,
  HighQuarterStride792From664.output,
  HighQuarterStride856From664.row8,
  HighQuarterStride856From664.row16,
  HighQuarterStride856From664.row24,
  HighQuarterStride856From664.row32,
  HighQuarterStride856From664.row40,
  HighQuarterStride856From664.row48,
  HighQuarterStride856From664.row56,
  HighQuarterStride856From664.output,
  HighQuarterStride920From664.row8,
  HighQuarterStride920From664.row16,
  HighQuarterStride920From664.row24,
  HighQuarterStride920From664.row32,
  HighQuarterStride920From664.row40,
  HighQuarterStride920From664.row48,
  HighQuarterStride920From664.row56,
  HighQuarterStride920From664.output,
  HighQuarterStride984From664.row8,
  HighQuarterStride984From664.row16,
  HighQuarterStride984From664.row24,
  HighQuarterStride984From664.row32,
  HighQuarterStride984From664.row40]

theorem replay_checked (i : Fin 31) :
    runQuarter4 7229 664 (56+8*i.val) HighQuarterSeed664.output=some (rows i) := by
  fin_cases i
  · exact HighQuarterStride728From664.checked56
  · exact HighQuarterStride728From664.joined
  · exact runQuarter4_join 7229 664 64 8 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked8
  · exact runQuarter4_join 7229 664 64 16 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked16
  · exact runQuarter4_join 7229 664 64 24 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked24
  · exact runQuarter4_join 7229 664 64 32 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked32
  · exact runQuarter4_join 7229 664 64 40 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked40
  · exact runQuarter4_join 7229 664 64 48 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked48
  · exact runQuarter4_join 7229 664 64 56 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked56
  · exact HighQuarterStride792From664.joined
  · exact runQuarter4_join 7229 664 128 8 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked8
  · exact runQuarter4_join 7229 664 128 16 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked16
  · exact runQuarter4_join 7229 664 128 24 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked24
  · exact runQuarter4_join 7229 664 128 32 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked32
  · exact runQuarter4_join 7229 664 128 40 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked40
  · exact runQuarter4_join 7229 664 128 48 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked48
  · exact runQuarter4_join 7229 664 128 56 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked56
  · exact HighQuarterStride856From664.joined
  · exact runQuarter4_join 7229 664 192 8 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked8
  · exact runQuarter4_join 7229 664 192 16 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked16
  · exact runQuarter4_join 7229 664 192 24 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked24
  · exact runQuarter4_join 7229 664 192 32 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked32
  · exact runQuarter4_join 7229 664 192 40 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked40
  · exact runQuarter4_join 7229 664 192 48 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked48
  · exact runQuarter4_join 7229 664 192 56 _ _ _ HighQuarterStride856From664.joined HighQuarterStride920From664.checked56
  · exact HighQuarterStride920From664.joined
  · exact runQuarter4_join 7229 664 256 8 _ _ _ HighQuarterStride920From664.joined HighQuarterStride984From664.checked8
  · exact runQuarter4_join 7229 664 256 16 _ _ _ HighQuarterStride920From664.joined HighQuarterStride984From664.checked16
  · exact runQuarter4_join 7229 664 256 24 _ _ _ HighQuarterStride920From664.joined HighQuarterStride984From664.checked24
  · exact runQuarter4_join 7229 664 256 32 _ _ _ HighQuarterStride920From664.joined HighQuarterStride984From664.checked32
  · exact runQuarter4_join 7229 664 256 40 _ _ _ HighQuarterStride920From664.joined HighQuarterStride984From664.checked40

theorem table_sound (i : Fin 31) {n A a : ℕ}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (720+8*i.val)) (expandQuarter (rows i)) := by
  have valid := HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a)
    (len:=56+8*i.val) large master height (replay_checked i)
  rwa [show 664+(56+8*i.val)=720+8*i.val by omega] at valid

#print axioms table_sound

end OppermannP2.HalfTable.Packed.TerminalAlignedH1821
