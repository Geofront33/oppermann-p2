import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000
set_option trace.Oppermann.packedD3 true

namespace UnitCutoff282From312
checkPackedQuarterStrideStage% 7229, 312, 7, 1, MiddleQuarter280.row32
end UnitCutoff282From312

namespace UnitCutoff282From320
checkPackedQuarterStrideStage% 7229, 320, 7, 1, MiddleQuarter280.row40
end UnitCutoff282From320

namespace UnitCutoff282From328
checkPackedQuarterStrideStage% 7229, 328, 7, 1, MiddleQuarter280.row48
end UnitCutoff282From328

namespace UnitCutoff282From336
checkPackedQuarterStrideStage% 7229, 336, 7, 1, MiddleQuarter280.row56
end UnitCutoff282From336

namespace D9UnitBank282Part1

noncomputable def rows : Fin 32 → Rows := ![
  UnitCutoff282From312.row1,
  UnitCutoff282From312.row2,
  UnitCutoff282From312.row3,
  UnitCutoff282From312.row4,
  UnitCutoff282From312.row5,
  UnitCutoff282From312.row6,
  UnitCutoff282From312.output,
  MiddleQuarter280.row40,
  UnitCutoff282From320.row1,
  UnitCutoff282From320.row2,
  UnitCutoff282From320.row3,
  UnitCutoff282From320.row4,
  UnitCutoff282From320.row5,
  UnitCutoff282From320.row6,
  UnitCutoff282From320.output,
  MiddleQuarter280.row48,
  UnitCutoff282From328.row1,
  UnitCutoff282From328.row2,
  UnitCutoff282From328.row3,
  UnitCutoff282From328.row4,
  UnitCutoff282From328.row5,
  UnitCutoff282From328.row6,
  UnitCutoff282From328.output,
  MiddleQuarter280.row56,
  UnitCutoff282From336.row1,
  UnitCutoff282From336.row2,
  UnitCutoff282From336.row3,
  UnitCutoff282From336.row4,
  UnitCutoff282From336.row5,
  UnitCutoff282From336.row6,
  UnitCutoff282From336.output,
  MiddleQuarter280.output]

theorem table_sound (i : Fin 32) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (313+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=225) large master height (runQuarter4_join 7229 88 224 1 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=226) large master height (runQuarter4_join 7229 88 224 2 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=227) large master height (runQuarter4_join 7229 88 224 3 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=228) large master height (runQuarter4_join 7229 88 224 4 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=229) large master height (runQuarter4_join 7229 88 224 5 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=230) large master height (runQuarter4_join 7229 88 224 6 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=231) large master height (runQuarter4_join 7229 88 224 7 _ _ _ (runQuarter4_join 7229 88 192 32 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked32) UnitCutoff282From312.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=232) large master height (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40)
  · exact HighD3QuarterStride.table_sound_from88 (len:=233) large master height (runQuarter4_join 7229 88 232 1 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=234) large master height (runQuarter4_join 7229 88 232 2 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=235) large master height (runQuarter4_join 7229 88 232 3 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=236) large master height (runQuarter4_join 7229 88 232 4 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=237) large master height (runQuarter4_join 7229 88 232 5 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=238) large master height (runQuarter4_join 7229 88 232 6 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=239) large master height (runQuarter4_join 7229 88 232 7 _ _ _ (runQuarter4_join 7229 88 192 40 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked40) UnitCutoff282From320.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=240) large master height (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48)
  · exact HighD3QuarterStride.table_sound_from88 (len:=241) large master height (runQuarter4_join 7229 88 240 1 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=242) large master height (runQuarter4_join 7229 88 240 2 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=243) large master height (runQuarter4_join 7229 88 240 3 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=244) large master height (runQuarter4_join 7229 88 240 4 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=245) large master height (runQuarter4_join 7229 88 240 5 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=246) large master height (runQuarter4_join 7229 88 240 6 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=247) large master height (runQuarter4_join 7229 88 240 7 _ _ _ (runQuarter4_join 7229 88 192 48 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked48) UnitCutoff282From328.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=248) large master height (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56)
  · exact HighD3QuarterStride.table_sound_from88 (len:=249) large master height (runQuarter4_join 7229 88 248 1 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=250) large master height (runQuarter4_join 7229 88 248 2 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=251) large master height (runQuarter4_join 7229 88 248 3 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=252) large master height (runQuarter4_join 7229 88 248 4 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=253) large master height (runQuarter4_join 7229 88 248 5 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=254) large master height (runQuarter4_join 7229 88 248 6 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=255) large master height (runQuarter4_join 7229 88 248 7 _ _ _ (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked56) UnitCutoff282From336.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=256) large master height (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked)

#print axioms table_sound

end D9UnitBank282Part1
end OppermannP2.HalfTable.Packed
