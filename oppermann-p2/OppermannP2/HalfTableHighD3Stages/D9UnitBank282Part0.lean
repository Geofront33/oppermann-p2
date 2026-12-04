import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000
set_option trace.Oppermann.packedD3 true

namespace UnitCutoff282From282
checkPackedQuarterStrideStage% 7229, 282, 5, 1, TerminalCutoff282.output
end UnitCutoff282From282

namespace UnitCutoff282From288
checkPackedQuarterStrideStage% 7229, 288, 7, 1, MiddleQuarter280.row8
end UnitCutoff282From288

namespace UnitCutoff282From296
checkPackedQuarterStrideStage% 7229, 296, 7, 1, MiddleQuarter280.row16
end UnitCutoff282From296

namespace UnitCutoff282From304
checkPackedQuarterStrideStage% 7229, 304, 7, 1, MiddleQuarter280.row24
end UnitCutoff282From304

namespace D9UnitBank282Part0

noncomputable def rows : Fin 30 → Rows := ![
  UnitCutoff282From282.row1,
  UnitCutoff282From282.row2,
  UnitCutoff282From282.row3,
  UnitCutoff282From282.row4,
  UnitCutoff282From282.output,
  MiddleQuarter280.row8,
  UnitCutoff282From288.row1,
  UnitCutoff282From288.row2,
  UnitCutoff282From288.row3,
  UnitCutoff282From288.row4,
  UnitCutoff282From288.row5,
  UnitCutoff282From288.row6,
  UnitCutoff282From288.output,
  MiddleQuarter280.row16,
  UnitCutoff282From296.row1,
  UnitCutoff282From296.row2,
  UnitCutoff282From296.row3,
  UnitCutoff282From296.row4,
  UnitCutoff282From296.row5,
  UnitCutoff282From296.row6,
  UnitCutoff282From296.output,
  MiddleQuarter280.row24,
  UnitCutoff282From304.row1,
  UnitCutoff282From304.row2,
  UnitCutoff282From304.row3,
  UnitCutoff282From304.row4,
  UnitCutoff282From304.row5,
  UnitCutoff282From304.row6,
  UnitCutoff282From304.output,
  MiddleQuarter280.row32]

theorem table_sound (i : Fin 30) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (283+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=195) large master height (runQuarter4_join 7229 88 194 1 _ _ _ (runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked) UnitCutoff282From282.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=196) large master height (runQuarter4_join 7229 88 194 2 _ _ _ (runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked) UnitCutoff282From282.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=197) large master height (runQuarter4_join 7229 88 194 3 _ _ _ (runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked) UnitCutoff282From282.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=198) large master height (runQuarter4_join 7229 88 194 4 _ _ _ (runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked) UnitCutoff282From282.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=199) large master height (runQuarter4_join 7229 88 194 5 _ _ _ (runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked) UnitCutoff282From282.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=200) large master height (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8)
  · exact HighD3QuarterStride.table_sound_from88 (len:=201) large master height (runQuarter4_join 7229 88 200 1 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=202) large master height (runQuarter4_join 7229 88 200 2 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=203) large master height (runQuarter4_join 7229 88 200 3 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=204) large master height (runQuarter4_join 7229 88 200 4 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=205) large master height (runQuarter4_join 7229 88 200 5 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=206) large master height (runQuarter4_join 7229 88 200 6 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=207) large master height (runQuarter4_join 7229 88 200 7 _ _ _ (runQuarter4_join 7229 88 192 8 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked8) UnitCutoff282From288.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=208) large master height (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16)
  · exact HighD3QuarterStride.table_sound_from88 (len:=209) large master height (runQuarter4_join 7229 88 208 1 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=210) large master height (runQuarter4_join 7229 88 208 2 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=211) large master height (runQuarter4_join 7229 88 208 3 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=212) large master height (runQuarter4_join 7229 88 208 4 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=213) large master height (runQuarter4_join 7229 88 208 5 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=214) large master height (runQuarter4_join 7229 88 208 6 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=215) large master height (runQuarter4_join 7229 88 208 7 _ _ _ (runQuarter4_join 7229 88 192 16 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked16) UnitCutoff282From296.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=216) large master height (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24)
  · exact HighD3QuarterStride.table_sound_from88 (len:=217) large master height (runQuarter4_join 7229 88 216 1 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=218) large master height (runQuarter4_join 7229 88 216 2 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=219) large master height (runQuarter4_join 7229 88 216 3 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=220) large master height (runQuarter4_join 7229 88 216 4 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=221) large master height (runQuarter4_join 7229 88 216 5 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=222) large master height (runQuarter4_join 7229 88 216 6 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=223) large master height (runQuarter4_join 7229 88 216 7 _ _ _ (runQuarter4_join 7229 88 192 24 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked24) UnitCutoff282From304.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=224) large master height (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32)

#print axioms table_sound

end D9UnitBank282Part0
end OppermannP2.HalfTable.Packed
