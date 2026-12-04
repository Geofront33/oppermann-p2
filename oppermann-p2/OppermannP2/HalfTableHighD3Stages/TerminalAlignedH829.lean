import OppermannP2.HalfTableHighD3QuarterStride
import OppermannP2.HalfTableHighD3Stages.HighQuarterSeed664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride728From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride792From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterStride856From664
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter280
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter408
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter472
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter536
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter600

/-! Aligned physical rows spanning more than one reference checkpoint. -/

namespace OppermannP2.HalfTable.Packed.TerminalAlignedH829
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000
set_option Elab.async false

noncomputable def rows : Fin 64 → Rows := ![
  MiddleQuarter280.row56,
  MiddleQuarter344.Seed.output,
  MiddleQuarter344.row8,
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
  MiddleQuarter600.Seed.output,
  MiddleQuarter600.row8,
  MiddleQuarter600.row16,
  MiddleQuarter600.row24,
  MiddleQuarter600.row32,
  MiddleQuarter600.row40,
  MiddleQuarter600.row48,
  MiddleQuarter600.row56,
  HighQuarterSeed664.output,
  HighQuarterStride728From664.row8,
  HighQuarterStride728From664.row16,
  HighQuarterStride728From664.row24,
  HighQuarterStride728From664.row32,
  HighQuarterStride728From664.row40,
  HighQuarterStride728From664.row48,
  HighQuarterStride728From664.row56,
  HighQuarterStride728From664.output,
  HighQuarterStride792From664.row8,
  HighQuarterStride792From664.row16,
  HighQuarterStride792From664.row24,
  HighQuarterStride792From664.row32,
  HighQuarterStride792From664.row40,
  HighQuarterStride792From664.row48,
  HighQuarterStride792From664.row56,
  HighQuarterStride792From664.output,
  HighQuarterStride856From664.row8,
  HighQuarterStride856From664.row16,
  HighQuarterStride856From664.row24,
  HighQuarterStride856From664.row32,
  HighQuarterStride856From664.row40,
  HighQuarterStride856From664.row48]

theorem table_sound (i : Fin 64) {n A a : ℕ}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (336+8*i.val)) (expandQuarter (rows i)) := by
  fin_cases i
  · exact HighD3QuarterStride.table_sound_from88 (len:=248) large master height (runQuarter4_join 7229 88 192 56 _ _ _ MiddleQuarter280.seed_checked (MiddleQuarter280.checked56))
  · exact HighD3QuarterStride.table_sound_from88 (len:=256) large master height (runQuarter4_join 7229 88 256 0 _ _ _ MiddleQuarter344.seed_checked (rfl))
  · exact HighD3QuarterStride.table_sound_from88 (len:=264) large master height (runQuarter4_join 7229 88 256 8 _ _ _ MiddleQuarter344.seed_checked (MiddleQuarter344.checked8))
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
  · exact HighD3QuarterStride.table_sound_from88 (len:=520) large master height (runQuarter4_join 7229 88 512 8 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked8))
  · exact HighD3QuarterStride.table_sound_from88 (len:=528) large master height (runQuarter4_join 7229 88 512 16 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked16))
  · exact HighD3QuarterStride.table_sound_from88 (len:=536) large master height (runQuarter4_join 7229 88 512 24 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked24))
  · exact HighD3QuarterStride.table_sound_from88 (len:=544) large master height (runQuarter4_join 7229 88 512 32 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked32))
  · exact HighD3QuarterStride.table_sound_from88 (len:=552) large master height (runQuarter4_join 7229 88 512 40 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked40))
  · exact HighD3QuarterStride.table_sound_from88 (len:=560) large master height (runQuarter4_join 7229 88 512 48 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked48))
  · exact HighD3QuarterStride.table_sound_from88 (len:=568) large master height (runQuarter4_join 7229 88 512 56 _ _ _ MiddleQuarter600.seed_checked (MiddleQuarter600.checked56))
  · exact HighD3QuarterStride.table_sound_checked (len:=0) large master height (rfl)
  · exact HighD3QuarterStride.table_sound_checked (len:=8) large master height (HighQuarterStride728From664.checked8)
  · exact HighD3QuarterStride.table_sound_checked (len:=16) large master height (HighQuarterStride728From664.checked16)
  · exact HighD3QuarterStride.table_sound_checked (len:=24) large master height (HighQuarterStride728From664.checked24)
  · exact HighD3QuarterStride.table_sound_checked (len:=32) large master height (HighQuarterStride728From664.checked32)
  · exact HighD3QuarterStride.table_sound_checked (len:=40) large master height (HighQuarterStride728From664.checked40)
  · exact HighD3QuarterStride.table_sound_checked (len:=48) large master height (HighQuarterStride728From664.checked48)
  · exact HighD3QuarterStride.table_sound_checked (len:=56) large master height (HighQuarterStride728From664.checked56)
  · exact HighD3QuarterStride.table_sound_checked (len:=64) large master height (HighQuarterStride728From664.joined)
  · exact HighD3QuarterStride.table_sound_checked (len:=72) large master height (runQuarter4_join 7229 664 64 8 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked8)
  · exact HighD3QuarterStride.table_sound_checked (len:=80) large master height (runQuarter4_join 7229 664 64 16 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked16)
  · exact HighD3QuarterStride.table_sound_checked (len:=88) large master height (runQuarter4_join 7229 664 64 24 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked24)
  · exact HighD3QuarterStride.table_sound_checked (len:=96) large master height (runQuarter4_join 7229 664 64 32 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked32)
  · exact HighD3QuarterStride.table_sound_checked (len:=104) large master height (runQuarter4_join 7229 664 64 40 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked40)
  · exact HighD3QuarterStride.table_sound_checked (len:=112) large master height (runQuarter4_join 7229 664 64 48 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked48)
  · exact HighD3QuarterStride.table_sound_checked (len:=120) large master height (runQuarter4_join 7229 664 64 56 _ _ _ HighQuarterStride728From664.joined HighQuarterStride792From664.checked56)
  · exact HighD3QuarterStride.table_sound_checked (len:=128) large master height (HighQuarterStride792From664.joined)
  · exact HighD3QuarterStride.table_sound_checked (len:=136) large master height (runQuarter4_join 7229 664 128 8 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked8)
  · exact HighD3QuarterStride.table_sound_checked (len:=144) large master height (runQuarter4_join 7229 664 128 16 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked16)
  · exact HighD3QuarterStride.table_sound_checked (len:=152) large master height (runQuarter4_join 7229 664 128 24 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked24)
  · exact HighD3QuarterStride.table_sound_checked (len:=160) large master height (runQuarter4_join 7229 664 128 32 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked32)
  · exact HighD3QuarterStride.table_sound_checked (len:=168) large master height (runQuarter4_join 7229 664 128 40 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked40)
  · exact HighD3QuarterStride.table_sound_checked (len:=176) large master height (runQuarter4_join 7229 664 128 48 _ _ _ HighQuarterStride792From664.joined HighQuarterStride856From664.checked48)

#print axioms table_sound
end OppermannP2.HalfTable.Packed.TerminalAlignedH829
