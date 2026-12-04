import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1240From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1304From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1368From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1432From664

/-! Reuse the checked cofactor rows at the aligned right sides of the rectangles. -/

namespace OppermannP2.HalfTable.Packed.TerminalAlignedH3019

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

noncomputable def rows : Fin 26 → Rows := ![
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
  HighQuarterStride1304From664.row56,
  HighQuarterStride1304From664.output,
  HighQuarterStride1368From664.row8,
  HighQuarterStride1368From664.row16,
  HighQuarterStride1368From664.row24,
  HighQuarterStride1368From664.row32,
  HighQuarterStride1368From664.row40,
  HighQuarterStride1368From664.row48,
  HighQuarterStride1368From664.row56,
  HighQuarterStride1368From664.output,
  HighQuarterStride1432From664.row8,
  HighQuarterStride1432From664.row16,
  HighQuarterStride1432From664.row24,
  HighQuarterStride1432From664.row32,
  HighQuarterStride1432From664.row40,
  HighQuarterStride1432From664.row48]

theorem replay_checked (i : Fin 26) :
    runQuarter4 7229 664 (552+8*i.val) HighQuarterSeed664.output=some (rows i) := by
  fin_cases i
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
  · exact HighQuarterStride1304From664.joined
  · exact runQuarter4_join 7229 664 640 8 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked8
  · exact runQuarter4_join 7229 664 640 16 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked16
  · exact runQuarter4_join 7229 664 640 24 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked24
  · exact runQuarter4_join 7229 664 640 32 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked32
  · exact runQuarter4_join 7229 664 640 40 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked40
  · exact runQuarter4_join 7229 664 640 48 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked48
  · exact runQuarter4_join 7229 664 640 56 _ _ _ HighQuarterStride1304From664.joined HighQuarterStride1368From664.checked56
  · exact HighQuarterStride1368From664.joined
  · exact runQuarter4_join 7229 664 704 8 _ _ _ HighQuarterStride1368From664.joined HighQuarterStride1432From664.checked8
  · exact runQuarter4_join 7229 664 704 16 _ _ _ HighQuarterStride1368From664.joined HighQuarterStride1432From664.checked16
  · exact runQuarter4_join 7229 664 704 24 _ _ _ HighQuarterStride1368From664.joined HighQuarterStride1432From664.checked24
  · exact runQuarter4_join 7229 664 704 32 _ _ _ HighQuarterStride1368From664.joined HighQuarterStride1432From664.checked32
  · exact runQuarter4_join 7229 664 704 40 _ _ _ HighQuarterStride1368From664.joined HighQuarterStride1432From664.checked40
  · exact runQuarter4_join 7229 664 704 48 _ _ _ HighQuarterStride1368From664.joined HighQuarterStride1432From664.checked48

theorem table_sound (i : Fin 26) {n A a : ℕ}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (1216+8*i.val)) (expandQuarter (rows i)) := by
  have valid := HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a)
    (len:=552+8*i.val) large master height (replay_checked i)
  rwa [show 664+(552+8*i.val)=1216+8*i.val by omega] at valid

#print axioms table_sound

end OppermannP2.HalfTable.Packed.TerminalAlignedH3019
