import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282

/-! Lower unit-score cofactor rows extending the already checked D3 trajectory. -/

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

namespace D9LowUnitFrom232
checkPackedQuarterStrideStage% 7229, 232, 7, 1, HighQuarterStride280.row16
end D9LowUnitFrom232

namespace D9LowUnitFrom240
checkPackedQuarterStrideStage% 7229, 240, 7, 1, HighQuarterStride280.row24
end D9LowUnitFrom240

namespace D9LowUnitFrom248
checkPackedQuarterStrideStage% 7229, 248, 7, 1, HighQuarterStride280.row32
end D9LowUnitFrom248

namespace D9UnitBankEarlyPart0

noncomputable def rows : Fin 24 → Rows := ![
  D9LowUnitFrom232.row1,
  D9LowUnitFrom232.row2,
  D9LowUnitFrom232.row3,
  D9LowUnitFrom232.row4,
  D9LowUnitFrom232.row5,
  D9LowUnitFrom232.row6,
  D9LowUnitFrom232.output,
  HighQuarterStride280.row24,
  D9LowUnitFrom240.row1,
  D9LowUnitFrom240.row2,
  D9LowUnitFrom240.row3,
  D9LowUnitFrom240.row4,
  D9LowUnitFrom240.row5,
  D9LowUnitFrom240.row6,
  D9LowUnitFrom240.output,
  HighQuarterStride280.row32,
  D9LowUnitFrom248.row1,
  D9LowUnitFrom248.row2,
  D9LowUnitFrom248.row3,
  D9LowUnitFrom248.row4,
  D9LowUnitFrom248.row5,
  D9LowUnitFrom248.row6,
  D9LowUnitFrom248.output,
  HighQuarterStride280.row40]

theorem table_sound (i : Fin 24) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (233+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=145) large master height (runQuarter4_join 7229 88 144 1 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=146) large master height (runQuarter4_join 7229 88 144 2 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=147) large master height (runQuarter4_join 7229 88 144 3 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=148) large master height (runQuarter4_join 7229 88 144 4 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=149) large master height (runQuarter4_join 7229 88 144 5 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=150) large master height (runQuarter4_join 7229 88 144 6 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=151) large master height (runQuarter4_join 7229 88 144 7 _ _ _ (runQuarter4_join 7229 88 128 16 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked16) D9LowUnitFrom232.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=152) large master height (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24)
  · exact HighD3QuarterStride.table_sound_from88 (len:=153) large master height (runQuarter4_join 7229 88 152 1 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=154) large master height (runQuarter4_join 7229 88 152 2 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=155) large master height (runQuarter4_join 7229 88 152 3 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=156) large master height (runQuarter4_join 7229 88 152 4 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=157) large master height (runQuarter4_join 7229 88 152 5 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=158) large master height (runQuarter4_join 7229 88 152 6 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=159) large master height (runQuarter4_join 7229 88 152 7 _ _ _ (runQuarter4_join 7229 88 128 24 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked24) D9LowUnitFrom240.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=160) large master height (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32)
  · exact HighD3QuarterStride.table_sound_from88 (len:=161) large master height (runQuarter4_join 7229 88 160 1 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=162) large master height (runQuarter4_join 7229 88 160 2 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=163) large master height (runQuarter4_join 7229 88 160 3 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=164) large master height (runQuarter4_join 7229 88 160 4 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=165) large master height (runQuarter4_join 7229 88 160 5 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=166) large master height (runQuarter4_join 7229 88 160 6 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=167) large master height (runQuarter4_join 7229 88 160 7 _ _ _ (runQuarter4_join 7229 88 128 32 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked32) D9LowUnitFrom248.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=168) large master height (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40)

#print axioms table_sound

end D9UnitBankEarlyPart0
end OppermannP2.HalfTable.Packed
