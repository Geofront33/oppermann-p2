import OppermannP2.HalfTableHighD3Stages.HighQuarterStride1436From664
import OppermannP2.HalfTableHighD3Stages.HighQuarterSeed

namespace OppermannP2.HalfTable.Packed.HighD3QuarterStride

open LegendreP2

set_option exponentiation.threshold 16000
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000

export HighQuarterStride1436From664 (output)

theorem replay_checked : runQuarter4 7229 664 772 HighQuarterSeed664.output=some output :=
  HighQuarterStride1436From664.joined

private theorem small_bounds {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 88) (read HighSmall352.output) := by
  have seed := seed_bounds (left:=A) (a:=a) (K:=28913) (master:=14432) (first:=0)
    large master height (by decide) (Nat.zero_le _) HighSeed.seedChecked
  rw [←smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)] at seed
  have base := runSmall_sound (start:=56) (steps:=296) le_rfl seed HighSmall352.through
  rw [show 56+296=352 by decide,smallWide_join] at base
  exact base

theorem table_sound_from88 {n A a len : ℕ} {words : Rows}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4)
    (checked : runQuarter4 7229 88 len HighQuarterSeed.output=some words) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (88+len)) (expandQuarter words) := by
  have selected := selectRows_sound (e:=7228) (small_bounds (A:=A) large master height)
  rw [HighQuarterSeed.selected] at selected
  exact runQuarter4_sound (start:=88) (count:=len) (by decide) selected checked

theorem table_sound_from_raw {n A a initial len : ℕ} {raw seed words : Rows}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4)
    (uncompressed : runQuarter 28913 88 initial HighSmall352.output=some raw)
    (selected : selectRows 7229 raw=seed)
    (checked : runQuarter4 7229 (88+initial) len seed=some words) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (88+initial+len)) (expandQuarter words) := by
  have base := runQuarter_sound (start:=88) (steps:=initial) le_rfl
    (small_bounds (A:=A) large master height) uncompressed
  have packed := selectRows_sound (e:=7228) base
  rw [selected] at packed
  exact runQuarter4_sound (start:=88+initial) (count:=len) (Nat.le_add_right 88 initial) packed checked

theorem table_sound_checked {n A a len : ℕ} {words : Rows}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4)
    (checked : runQuarter4 7229 664 len HighQuarterSeed664.output=some words) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (664+len)) (expandQuarter words) := by
  have base := small_bounds (A:=A) large master height
  have base := runQuarter_sound (start:=88) (steps:=576) le_rfl base HighQuarter664.joined
  have selected := selectRows_sound (e:=7228) base
  rw [HighQuarterSeed664.selected] at selected
  exact runQuarter4_sound (start:=664) (count:=len) (by decide) selected checked

theorem table_sound_at {n A a : ℕ} (large : 2^48 ≤ n) (master : a ≤ 14432)
    (height : 2^a ≤ ((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix 1436) (expandQuarter output) :=
  table_sound_checked (n:=n) (A:=A) (a:=a) (len:=772) large master height replay_checked

theorem table_sound {n A : ℕ} (large : 2^48 ≤ n) (height : 2^14364 ≤ ((n+1)^2-1)^4) :
    Bounds 152 n A 28913 (quarterPrefix 1436) (expandQuarter output) :=
  table_sound_at (n:=n) (A:=A) (a:=14364) large (by decide) height

#print axioms table_sound
#print axioms table_sound_from88
#print axioms table_sound_from_raw

end OppermannP2.HalfTable.Packed.HighD3QuarterStride
