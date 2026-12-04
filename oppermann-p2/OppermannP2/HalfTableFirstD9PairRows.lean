import OppermannP2.HalfTableFirstD9
import OppermannP2.HalfTableWideRows

/-! The width and origin for the first physical pair rows are those of
the verified first marking row. -/

namespace OppermannP2.HalfTable.Packed.FirstD9Pairs

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
checkWideRows% 3945, 190, 252, FirstD9.output

noncomputable def table (cutoff : ℕ) : Table := read (data[cutoff-191]?.getD (0,0))

theorem rows_length : data.length = 62 := by rfl

theorem table_sound_at (theta : Theta4) (root : ThetaRoot) {n left cutoff a : ℕ}
    (hn : 2^48 ≤ n) (before : a ≤ 1956) (height : 2^a ≤ ((n+1)^2-1)^4)
    (lo : 191 ≤ cutoff) (hi : cutoff ≤ 252) :
    Bounds (2*(1956-a)) n left 3945 (quarterPrefix cutoff) (table cutoff) := by
  have offset : 2*(7344-a)+16-10792 = 2*(1956-a) := by omega
  have raw := replay_sound (left:=left) (master:=7344) (steps:=102) (first:=10792)
    theta root hn (by omega) height (by decide) (by omega) FirstD9.replay_checked
  have seed : Bounds (2*(1956-a)) n left 3945 (quarterPrefix 190) (read FirstD9.output) := by
    simpa only [offset] using raw
  have h := verified.sound theta root (by decide : 88 ≤ 190) seed (i := cutoff-191)
    (by rw [rows_length]; omega)
  rwa [show 190+(cutoff-191+1) = cutoff by omega] at h

theorem table_sound (theta : Theta4) (root : ThetaRoot) {n left cutoff : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1956 ≤ ((n+1)^2-1)^4)
    (lo : 191 ≤ cutoff) (hi : cutoff ≤ 252) :
    Bounds 0 n left 3945 (quarterPrefix cutoff) (table cutoff) :=
  table_sound_at theta root hn le_rfl height lo hi

#print axioms table_sound_at

end OppermannP2.HalfTable.Packed.FirstD9Pairs
