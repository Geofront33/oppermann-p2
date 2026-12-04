import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000
set_option trace.Oppermann.packedD3 true

namespace UnitCutoff282From344
checkPackedQuarterStrideStage% 7229, 344, 7, 1, MiddleQuarter280.output
end UnitCutoff282From344

namespace UnitCutoff282From352
checkPackedQuarterStrideStage% 7229, 352, 7, 1, MiddleQuarter344.row8
end UnitCutoff282From352

namespace UnitCutoff282From360
checkPackedQuarterStrideStage% 7229, 360, 7, 1, MiddleQuarter344.row16
end UnitCutoff282From360

namespace UnitCutoff282From368
checkPackedQuarterStrideStage% 7229, 368, 7, 1, MiddleQuarter344.row24
end UnitCutoff282From368

namespace D9UnitBank282Part2

noncomputable def rows : Fin 32 → Rows := ![
  UnitCutoff282From344.row1,
  UnitCutoff282From344.row2,
  UnitCutoff282From344.row3,
  UnitCutoff282From344.row4,
  UnitCutoff282From344.row5,
  UnitCutoff282From344.row6,
  UnitCutoff282From344.output,
  MiddleQuarter344.row8,
  UnitCutoff282From352.row1,
  UnitCutoff282From352.row2,
  UnitCutoff282From352.row3,
  UnitCutoff282From352.row4,
  UnitCutoff282From352.row5,
  UnitCutoff282From352.row6,
  UnitCutoff282From352.output,
  MiddleQuarter344.row16,
  UnitCutoff282From360.row1,
  UnitCutoff282From360.row2,
  UnitCutoff282From360.row3,
  UnitCutoff282From360.row4,
  UnitCutoff282From360.row5,
  UnitCutoff282From360.row6,
  UnitCutoff282From360.output,
  MiddleQuarter344.row24,
  UnitCutoff282From368.row1,
  UnitCutoff282From368.row2,
  UnitCutoff282From368.row3,
  UnitCutoff282From368.row4,
  UnitCutoff282From368.row5,
  UnitCutoff282From368.row6,
  UnitCutoff282From368.output,
  MiddleQuarter344.row32]

theorem table_sound (i : Fin 32) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (345+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=257) large master height (runQuarter4_join 7229 88 256 1 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=258) large master height (runQuarter4_join 7229 88 256 2 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=259) large master height (runQuarter4_join 7229 88 256 3 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=260) large master height (runQuarter4_join 7229 88 256 4 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=261) large master height (runQuarter4_join 7229 88 256 5 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=262) large master height (runQuarter4_join 7229 88 256 6 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=263) large master height (runQuarter4_join 7229 88 256 7 _ _ _ (runQuarter4_join 7229 88 192 64 _ _ _ MiddleQuarter280.seed_checked MiddleQuarter280.checked) UnitCutoff282From344.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=264) large master height (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8)
  · exact HighD3QuarterStride.table_sound_from88 (len:=265) large master height (runQuarter4_join 7229 88 264 1 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=266) large master height (runQuarter4_join 7229 88 264 2 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=267) large master height (runQuarter4_join 7229 88 264 3 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=268) large master height (runQuarter4_join 7229 88 264 4 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=269) large master height (runQuarter4_join 7229 88 264 5 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=270) large master height (runQuarter4_join 7229 88 264 6 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=271) large master height (runQuarter4_join 7229 88 264 7 _ _ _ (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked8) UnitCutoff282From352.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=272) large master height (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16)
  · exact HighD3QuarterStride.table_sound_from88 (len:=273) large master height (runQuarter4_join 7229 88 272 1 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=274) large master height (runQuarter4_join 7229 88 272 2 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=275) large master height (runQuarter4_join 7229 88 272 3 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=276) large master height (runQuarter4_join 7229 88 272 4 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=277) large master height (runQuarter4_join 7229 88 272 5 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=278) large master height (runQuarter4_join 7229 88 272 6 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=279) large master height (runQuarter4_join 7229 88 272 7 _ _ _ (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked16) UnitCutoff282From360.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=280) large master height (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24)
  · exact HighD3QuarterStride.table_sound_from88 (len:=281) large master height (runQuarter4_join 7229 88 280 1 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=282) large master height (runQuarter4_join 7229 88 280 2 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=283) large master height (runQuarter4_join 7229 88 280 3 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=284) large master height (runQuarter4_join 7229 88 280 4 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=285) large master height (runQuarter4_join 7229 88 280 5 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=286) large master height (runQuarter4_join 7229 88 280 6 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=287) large master height (runQuarter4_join 7229 88 280 7 _ _ _ (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked24) UnitCutoff282From368.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=288) large master height (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked MiddleQuarter344.checked32)

#print axioms table_sound

end D9UnitBank282Part2
end OppermannP2.HalfTable.Packed
