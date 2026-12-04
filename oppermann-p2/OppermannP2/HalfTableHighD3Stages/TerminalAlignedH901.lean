import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter408
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter472
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter536
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter600

/-! Aligned physical rows spanning more than one reference checkpoint. -/

namespace OppermannP2.HalfTable.Packed.TerminalAlignedH901
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000
set_option Elab.async false

noncomputable def rows : Fin 31 → Rows := ![
  MiddleQuarter344.row16,
  MiddleQuarter344.row24,
  MiddleQuarter344.row32,
  MiddleQuarter344.row40,
  MiddleQuarter344.row48,
  MiddleQuarter344.row56,
  MiddleQuarter408.Seed.output,
  MiddleQuarter408.row8,
  MiddleQuarter408.row16,
  MiddleQuarter408.row24,
  MiddleQuarter408.row32,
  MiddleQuarter408.row40,
  MiddleQuarter408.row48,
  MiddleQuarter408.row56,
  MiddleQuarter472.Seed.output,
  MiddleQuarter472.row8,
  MiddleQuarter472.row16,
  MiddleQuarter472.row24,
  MiddleQuarter472.row32,
  MiddleQuarter472.row40,
  MiddleQuarter472.row48,
  MiddleQuarter472.row56,
  MiddleQuarter536.Seed.output,
  MiddleQuarter536.row8,
  MiddleQuarter536.row16,
  MiddleQuarter536.row24,
  MiddleQuarter536.row32,
  MiddleQuarter536.row40,
  MiddleQuarter536.row48,
  MiddleQuarter536.row56,
  MiddleQuarter600.Seed.output]

theorem table_sound (i : Fin 31) {n A a : ℕ}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (360+8*i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=272) large master height (runQuarter4_join 7229 88 256 16 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked16))
  · exact HighD3QuarterStride.table_sound_from88 (len:=280) large master height (runQuarter4_join 7229 88 256 24 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked24))
  · exact HighD3QuarterStride.table_sound_from88 (len:=288) large master height (runQuarter4_join 7229 88 256 32 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked32))
  · exact HighD3QuarterStride.table_sound_from88 (len:=296) large master height (runQuarter4_join 7229 88 256 40 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked40))
  · exact HighD3QuarterStride.table_sound_from88 (len:=304) large master height (runQuarter4_join 7229 88 256 48 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked48))
  · exact HighD3QuarterStride.table_sound_from88 (len:=312) large master height (runQuarter4_join 7229 88 256 56 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked56))
  · exact HighD3QuarterStride.table_sound_from88 (len:=320) large master height (runQuarter4_join 7229 88 320 0 _ _ _ MiddleQuarter408.seed_checked (rfl))
  · exact HighD3QuarterStride.table_sound_from88 (len:=328) large master height (runQuarter4_join 7229 88 320 8 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked8))
  · exact HighD3QuarterStride.table_sound_from88 (len:=336) large master height (runQuarter4_join 7229 88 320 16 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked16))
  · exact HighD3QuarterStride.table_sound_from88 (len:=344) large master height (runQuarter4_join 7229 88 320 24 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked24))
  · exact HighD3QuarterStride.table_sound_from88 (len:=352) large master height (runQuarter4_join 7229 88 320 32 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked32))
  · exact HighD3QuarterStride.table_sound_from88 (len:=360) large master height (runQuarter4_join 7229 88 320 40 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked40))
  · exact HighD3QuarterStride.table_sound_from88 (len:=368) large master height (runQuarter4_join 7229 88 320 48 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked48))
  · exact HighD3QuarterStride.table_sound_from88 (len:=376) large master height (runQuarter4_join 7229 88 320 56 _ _ _ MiddleQuarter408.seed_checked (MiddleQuarter408.checked56))
  · exact HighD3QuarterStride.table_sound_from88 (len:=384) large master height (runQuarter4_join 7229 88 384 0 _ _ _ MiddleQuarter472.seed_checked (rfl))
  · exact HighD3QuarterStride.table_sound_from88 (len:=392) large master height (runQuarter4_join 7229 88 384 8 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked8))
  · exact HighD3QuarterStride.table_sound_from88 (len:=400) large master height (runQuarter4_join 7229 88 384 16 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked16))
  · exact HighD3QuarterStride.table_sound_from88 (len:=408) large master height (runQuarter4_join 7229 88 384 24 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked24))
  · exact HighD3QuarterStride.table_sound_from88 (len:=416) large master height (runQuarter4_join 7229 88 384 32 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked32))
  · exact HighD3QuarterStride.table_sound_from88 (len:=424) large master height (runQuarter4_join 7229 88 384 40 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked40))
  · exact HighD3QuarterStride.table_sound_from88 (len:=432) large master height (runQuarter4_join 7229 88 384 48 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked48))
  · exact HighD3QuarterStride.table_sound_from88 (len:=440) large master height (runQuarter4_join 7229 88 384 56 _ _ _ MiddleQuarter472.seed_checked (MiddleQuarter472.checked56))
  · exact HighD3QuarterStride.table_sound_from88 (len:=448) large master height (runQuarter4_join 7229 88 448 0 _ _ _ MiddleQuarter536.seed_checked (rfl))
  · exact HighD3QuarterStride.table_sound_from88 (len:=456) large master height (runQuarter4_join 7229 88 448 8 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked8))
  · exact HighD3QuarterStride.table_sound_from88 (len:=464) large master height (runQuarter4_join 7229 88 448 16 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked16))
  · exact HighD3QuarterStride.table_sound_from88 (len:=472) large master height (runQuarter4_join 7229 88 448 24 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked24))
  · exact HighD3QuarterStride.table_sound_from88 (len:=480) large master height (runQuarter4_join 7229 88 448 32 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked32))
  · exact HighD3QuarterStride.table_sound_from88 (len:=488) large master height (runQuarter4_join 7229 88 448 40 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked40))
  · exact HighD3QuarterStride.table_sound_from88 (len:=496) large master height (runQuarter4_join 7229 88 448 48 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked48))
  · exact HighD3QuarterStride.table_sound_from88 (len:=504) large master height (runQuarter4_join 7229 88 448 56 _ _ _ MiddleQuarter536.seed_checked (MiddleQuarter536.checked56))
  · exact HighD3QuarterStride.table_sound_from88 (len:=512) large master height (runQuarter4_join 7229 88 512 0 _ _ _ MiddleQuarter600.seed_checked (rfl))

#print axioms table_sound
end OppermannP2.HalfTable.Packed.TerminalAlignedH901
