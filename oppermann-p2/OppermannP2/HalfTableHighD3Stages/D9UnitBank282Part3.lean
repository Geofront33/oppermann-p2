import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000
set_option trace.Oppermann.packedD3 true

namespace UnitCutoff282From376
checkPackedQuarterStrideStage% 7229, 376, 7, 1, MiddleQuarter344.row32
end UnitCutoff282From376

namespace D9UnitBank282Part3

noncomputable def rows : Fin 8 → Rows := ![
  UnitCutoff282From376.row1,
  UnitCutoff282From376.row2,
  UnitCutoff282From376.row3,
  UnitCutoff282From376.row4,
  UnitCutoff282From376.row5,
  UnitCutoff282From376.row6,
  UnitCutoff282From376.output,
  MiddleQuarter344.row40]

theorem table_sound (i : Fin 8) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (377+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=289) large master height (runQuarter4_join 7229 88 288 1 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=290) large master height (runQuarter4_join 7229 88 288 2 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=291) large master height (runQuarter4_join 7229 88 288 3 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=292) large master height (runQuarter4_join 7229 88 288 4 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=293) large master height (runQuarter4_join 7229 88 288 5 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=294) large master height (runQuarter4_join 7229 88 288 6 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=295) large master height (runQuarter4_join 7229 88 288 7 _ _ _ (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32) UnitCutoff282From376.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=296) large master height (runQuarter4_join 7229 88 256 40 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked40)

#print axioms table_sound

end D9UnitBank282Part3
end OppermannP2.HalfTable.Packed
