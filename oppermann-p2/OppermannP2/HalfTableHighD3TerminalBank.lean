import OppermannP2.HalfTableHighD3Stages.TerminalStride934

/-! The 24 exact cofactor cutoffs of the first terminal D9 band. -/

namespace OppermannP2.HalfTable.Packed.HighD3TerminalBank

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 16000

noncomputable def rows : Fin 24 → Rows := ![
  TerminalStride806.row8, TerminalStride806.row16, TerminalStride806.row24,
  TerminalStride806.row32, TerminalStride806.row40, TerminalStride806.row48,
  TerminalStride806.row56, TerminalStride806.output, TerminalStride870.row8,
  TerminalStride870.row16, TerminalStride870.row24, TerminalStride870.row32,
  TerminalStride870.row40, TerminalStride870.row48, TerminalStride870.row56,
  TerminalStride870.output, TerminalStride934.row8, TerminalStride934.row16,
  TerminalStride934.row24, TerminalStride934.row32, TerminalStride934.row40,
  TerminalStride934.row48, TerminalStride934.row56, TerminalStride934.output]

theorem replay_checked (i : Fin 24) :
    runQuarter4 7229 664 (86+8*i.val) HighQuarterSeed664.output=some (rows i) := by
  fin_cases i
  · exact runQuarter4_join 7229 664 78 8 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked8
  · exact runQuarter4_join 7229 664 78 16 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked16
  · exact runQuarter4_join 7229 664 78 24 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked24
  · exact runQuarter4_join 7229 664 78 32 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked32
  · exact runQuarter4_join 7229 664 78 40 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked40
  · exact runQuarter4_join 7229 664 78 48 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked48
  · exact runQuarter4_join 7229 664 78 56 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked56
  · exact runQuarter4_join 7229 664 78 64 _ _ _ HighD3TerminalSeed.replay_checked TerminalStride806.checked
  · exact runQuarter4_join 7229 664 142 8 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked8
  · exact runQuarter4_join 7229 664 142 16 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked16
  · exact runQuarter4_join 7229 664 142 24 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked24
  · exact runQuarter4_join 7229 664 142 32 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked32
  · exact runQuarter4_join 7229 664 142 40 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked40
  · exact runQuarter4_join 7229 664 142 48 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked48
  · exact runQuarter4_join 7229 664 142 56 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked56
  · exact runQuarter4_join 7229 664 142 64 _ _ _ TerminalStride806.replay_checked TerminalStride870.checked
  · exact runQuarter4_join 7229 664 206 8 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked8
  · exact runQuarter4_join 7229 664 206 16 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked16
  · exact runQuarter4_join 7229 664 206 24 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked24
  · exact runQuarter4_join 7229 664 206 32 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked32
  · exact runQuarter4_join 7229 664 206 40 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked40
  · exact runQuarter4_join 7229 664 206 48 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked48
  · exact runQuarter4_join 7229 664 206 56 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked56
  · exact runQuarter4_join 7229 664 206 64 _ _ _ TerminalStride870.replay_checked TerminalStride934.checked

theorem table_sound (i : Fin 24) {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (750+8*i.val)) (expandQuarter (rows i)) := by
  have result := HighD3QuarterStride.table_sound_checked (n:=n) (A:=A) (a:=a)
    (len:=86+8*i.val) large master height (replay_checked i)
  rwa [show 664+(86+8*i.val)=750+8*i.val by omega] at result

#print axioms table_sound

end OppermannP2.HalfTable.Packed.HighD3TerminalBank
