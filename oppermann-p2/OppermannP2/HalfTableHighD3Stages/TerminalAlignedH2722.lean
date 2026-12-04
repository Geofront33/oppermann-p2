import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1112From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1176From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1240From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1304From664

/-! Reuse the checked cofactor rows at the aligned right sides of the rectangles. -/

namespace OppermannP2.HalfTable.Packed.TerminalAlignedH2722

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

noncomputable def rows : Fin 26 → Rows := ![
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
  HighQuarterStride1240From664.row48,
  HighQuarterStride1240From664.row56,
  HighQuarterStride1240From664.output,
  HighQuarterStride1304From664.row8,
  HighQuarterStride1304From664.row16,
  HighQuarterStride1304From664.row24,
  HighQuarterStride1304From664.row32,
  HighQuarterStride1304From664.row40,
  HighQuarterStride1304From664.row48,
  HighQuarterStride1304From664.row56]

theorem replay_checked (i : Fin 26) :
    runQuarter4 7229 664 (432+8*i.val) HighQuarterSeed664.output=some (rows i) := by
  fin_cases i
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
  · exact runQuarter4_join 7229 664 512 56 _ _ _ HighQuarterStride1176From664.joined HighQuarterStride1240From664.checked56
  · exact HighQuarterStride1240From664.joined
  · exact runQuarter4_join 7229 664 576 8 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked8
  · exact runQuarter4_join 7229 664 576 16 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked16
  · exact runQuarter4_join 7229 664 576 24 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked24
  · exact runQuarter4_join 7229 664 576 32 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked32
  · exact runQuarter4_join 7229 664 576 40 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked40
  · exact runQuarter4_join 7229 664 576 48 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked48
  · exact runQuarter4_join 7229 664 576 56 _ _ _ HighQuarterStride1240From664.joined HighQuarterStride1304From664.checked56

theorem table_sound (i : Fin 26) {n A a : ℕ}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (1096+8*i.val)) (expandQuarter (rows i)) := by
  have valid := HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a)
    (len:=432+8*i.val) large master height (replay_checked i)
  rwa [show 664+(432+8*i.val)=1096+8*i.val by omega] at valid

#print axioms table_sound

end OppermannP2.HalfTable.Packed.TerminalAlignedH2722
