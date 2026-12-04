import OppermannP2.Analytic.D9RunTable1144
import OppermannP2.Analytic.D9RunMargin1154
import OppermannP2.Analytic.D9TerminalNumbers1154
import OppermannP2.Analytic.D9TerminalPairs1154

/-! Both Oppermann half windows throughout the band starting at binary height 1154. -/

namespace OppermannP2.D9Terminal.H1154

open Finset FineD9
open H1144 (runSpatial runSpatial_total runSpatial_sound)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.TerminalCutoff462 (table_sound)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000



theorem verified_height {n h : ℕ} (first : 1154≤h) (last : h<1156)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have anchored : 2^4572≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 4572≤4*h by omega)).trans raw
  have refundLower : 2^4616≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 4616≤4*h by omega)).trans raw
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have markLower : 2^4572≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤ 2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=462) (Y:=2254) («width»:=28913) (offset:=offset h) (split:=543)
    (F:=155757973115) (B:=rough h) (H:=8316534437847) (S:=87064641671) (T:=top h)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic runSpatial
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_checked last).ge harmonic_exact.le runSpatial_total.le (top_checked last) (positive_run_margin first last)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (462/4) ((2254-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (runSpatial_sound theta hn side markLower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund_read large left refundLower (by omega)

theorem verified {n : ℕ} (lo : 2^1154≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1156) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H1154
