import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282

/-! Lower unit-score cofactor rows extending the already checked D3 trajectory. -/

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

namespace D9LowUnitFrom256
checkPackedQuarterStrideStage% 7229, 256, 7, 1, HighQuarterStride280.row40
end D9LowUnitFrom256

namespace D9LowUnitFrom264
checkPackedQuarterStrideStage% 7229, 264, 7, 1, HighQuarterStride280.row48
end D9LowUnitFrom264

namespace D9LowUnitFrom272
checkPackedQuarterStrideStage% 7229, 272, 7, 1, HighQuarterStride280.row56
end D9LowUnitFrom272

namespace D9LowUnitFrom280
checkPackedQuarterStrideStage% 7229, 280, 1, 1, HighQuarterStride280.output
end D9LowUnitFrom280

namespace D9UnitBankEarlyPart1

noncomputable def rows : Fin 26 → Rows := ![
  D9LowUnitFrom256.row1,
  D9LowUnitFrom256.row2,
  D9LowUnitFrom256.row3,
  D9LowUnitFrom256.row4,
  D9LowUnitFrom256.row5,
  D9LowUnitFrom256.row6,
  D9LowUnitFrom256.output,
  HighQuarterStride280.row48,
  D9LowUnitFrom264.row1,
  D9LowUnitFrom264.row2,
  D9LowUnitFrom264.row3,
  D9LowUnitFrom264.row4,
  D9LowUnitFrom264.row5,
  D9LowUnitFrom264.row6,
  D9LowUnitFrom264.output,
  HighQuarterStride280.row56,
  D9LowUnitFrom272.row1,
  D9LowUnitFrom272.row2,
  D9LowUnitFrom272.row3,
  D9LowUnitFrom272.row4,
  D9LowUnitFrom272.row5,
  D9LowUnitFrom272.row6,
  D9LowUnitFrom272.output,
  HighQuarterStride280.output,
  D9LowUnitFrom280.output,
  TerminalCutoff282.output]

theorem table_sound (i : Fin 26) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (257+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=169) large master height (runQuarter4_join 7229 88 168 1 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=170) large master height (runQuarter4_join 7229 88 168 2 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=171) large master height (runQuarter4_join 7229 88 168 3 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=172) large master height (runQuarter4_join 7229 88 168 4 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=173) large master height (runQuarter4_join 7229 88 168 5 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=174) large master height (runQuarter4_join 7229 88 168 6 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=175) large master height (runQuarter4_join 7229 88 168 7 _ _ _ (runQuarter4_join 7229 88 128 40 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked40) D9LowUnitFrom256.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=176) large master height (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48)
  · exact HighD3QuarterStride.table_sound_from88 (len:=177) large master height (runQuarter4_join 7229 88 176 1 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=178) large master height (runQuarter4_join 7229 88 176 2 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=179) large master height (runQuarter4_join 7229 88 176 3 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=180) large master height (runQuarter4_join 7229 88 176 4 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=181) large master height (runQuarter4_join 7229 88 176 5 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=182) large master height (runQuarter4_join 7229 88 176 6 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=183) large master height (runQuarter4_join 7229 88 176 7 _ _ _ (runQuarter4_join 7229 88 128 48 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked48) D9LowUnitFrom264.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=184) large master height (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56)
  · exact HighD3QuarterStride.table_sound_from88 (len:=185) large master height (runQuarter4_join 7229 88 184 1 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked1)
  · exact HighD3QuarterStride.table_sound_from88 (len:=186) large master height (runQuarter4_join 7229 88 184 2 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked2)
  · exact HighD3QuarterStride.table_sound_from88 (len:=187) large master height (runQuarter4_join 7229 88 184 3 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked3)
  · exact HighD3QuarterStride.table_sound_from88 (len:=188) large master height (runQuarter4_join 7229 88 184 4 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked4)
  · exact HighD3QuarterStride.table_sound_from88 (len:=189) large master height (runQuarter4_join 7229 88 184 5 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked5)
  · exact HighD3QuarterStride.table_sound_from88 (len:=190) large master height (runQuarter4_join 7229 88 184 6 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked6)
  · exact HighD3QuarterStride.table_sound_from88 (len:=191) large master height (runQuarter4_join 7229 88 184 7 _ _ _ (runQuarter4_join 7229 88 128 56 _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked56) D9LowUnitFrom272.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=192) large master height HighQuarterStride280.joined
  · exact HighD3QuarterStride.table_sound_from88 (len:=193) large master height (runQuarter4_join 7229 88 192 1 _ _ _ HighQuarterStride280.joined D9LowUnitFrom280.checked)
  · exact HighD3QuarterStride.table_sound_from88 (len:=194) large master height (runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked)

#print axioms table_sound

end D9UnitBankEarlyPart1
end OppermannP2.HalfTable.Packed
