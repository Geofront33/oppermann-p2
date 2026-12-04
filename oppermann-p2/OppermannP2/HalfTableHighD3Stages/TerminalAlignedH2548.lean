import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1048From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1112From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1176From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1240From664

/-! Reuse the checked cofactor rows at the aligned right sides of the rectangles. -/

namespace OppermannP2.HalfTable.Packed.TerminalAlignedH2548

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

noncomputable def rows : Fin 26 → Rows := ![
  HighQuarterStride1048From664.row40,
  HighQuarterStride1048From664.row48,
  HighQuarterStride1048From664.row56,
  HighQuarterStride1048From664.output,
  HighQuarterStride1112From664.row8,
  HighQuarterStride1112From664.row16,
  HighQuarterStride1112From664.row24,
  HighQuarterStride1112From664.row32,
  HighQuarterStride1112From664.row40,
  HighQuarterStride1112From664.row48,
  HighQuarterStride1112From664.row56,
  HighQuarterStride1112From664.output,
  HighQuarterStride1176From664.row8,
  HighQuarterStride1176From664.row16,
  HighQuarterStride1176From664.row24,
  HighQuarterStride1176From664.row32,
  HighQuarterStride1176From664.row40,
  HighQuarterStride1176From664.row48,
  HighQuarterStride1176From664.row56,
  HighQuarterStride1176From664.output,
  HighQuarterStride1240From664.row8,
  HighQuarterStride1240From664.row16,
  HighQuarterStride1240From664.row24,
  HighQuarterStride1240From664.row32,
  HighQuarterStride1240From664.row40,
  HighQuarterStride1240From664.row48]

theorem replay_checked (i : Fin 26) :
    runQuarter4 7229 664 (360+8*i.val) HighQuarterSeed664.output=some (rows i) := by
  fin_cases i
  · exact runQuarter4_join 7229 664 320 40 _ _ _ HighQuarterStride984From664.joined HighQuarterStride1048From664.checked40
  · exact runQuarter4_join 7229 664 320 48 _ _ _ HighQuarterStride984From664.joined HighQuarterStride1048From664.checked48
  · exact runQuarter4_join 7229 664 320 56 _ _ _ HighQuarterStride984From664.joined HighQuarterStride1048From664.checked56
  · exact HighQuarterStride1048From664.joined
  · exact runQuarter4_join 7229 664 384 8 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked8
  · exact runQuarter4_join 7229 664 384 16 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked16
  · exact runQuarter4_join 7229 664 384 24 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked24
  · exact runQuarter4_join 7229 664 384 32 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked32
  · exact runQuarter4_join 7229 664 384 40 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked40
  · exact runQuarter4_join 7229 664 384 48 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked48
  · exact runQuarter4_join 7229 664 384 56 _ _ _ HighQuarterStride1048From664.joined HighQuarterStride1112From664.checked56
  · exact HighQuarterStride1112From664.joined
  · exact runQuarter4_join 7229 664 448 8 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked8
  · exact runQuarter4_join 7229 664 448 16 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked16
  · exact runQuarter4_join 7229 664 448 24 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked24
  · exact runQuarter4_join 7229 664 448 32 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked32
  · exact runQuarter4_join 7229 664 448 40 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked40
  · exact runQuarter4_join 7229 664 448 48 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked48
  · exact runQuarter4_join 7229 664 448 56 _ _ _ HighQuarterStride1112From664.joined HighQuarterStride1176From664.checked56
  · exact HighQuarterStride1176From664.joined
  · exact runQuarter4_join 7229 664 512 8 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked8
  · exact runQuarter4_join 7229 664 512 16 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked16
  · exact runQuarter4_join 7229 664 512 24 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked24
  · exact runQuarter4_join 7229 664 512 32 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked32
  · exact runQuarter4_join 7229 664 512 40 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked40
  · exact runQuarter4_join 7229 664 512 48 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked48

theorem table_sound (i : Fin 26) {n A a : ℕ}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (1024+8*i.val)) (expandQuarter (rows i)) := by
  have valid := HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a)
    (len:=360+8*i.val) large master height (replay_checked i)
  rwa [show 664+(360+8*i.val)=1024+8*i.val by omega] at valid

#print axioms table_sound

end OppermannP2.HalfTable.Packed.TerminalAlignedH2548
