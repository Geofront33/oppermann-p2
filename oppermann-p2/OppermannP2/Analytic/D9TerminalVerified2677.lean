import OppermannP2.Analytic.D9TerminalNumbers2677
import OppermannP2.Analytic.D9TerminalPairs2677
import OppermannP2.Analytic.D9TerminalSpatialBudget2677

/-! Both half windows throughout the terminal D9 band starting at height 2677. -/

namespace OppermannP2.D9Terminal.H2677

open Finset FineD9
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.TerminalCutoff1082 (table_sound)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000

theorem verified_height {n h : ℕ} (first : 2677≤ h) (last : h<2722)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have anchored : 2^10708≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 10708≤ 4*h by omega)).trans raw
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤ 2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=1082) (Y:=5306) («width»:=28913) (offset:=offset h) (split:=1306)
    (F:=127637973363) (B:=rough h) (H:=8423761860297) (S:=spatialLimit h) (T:=top h)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic (spatialAt h)
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_checked last).ge harmonic_exact.le ?_ (top_checked last) (positive_height first last)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (1082/4) ((5306-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (rectangle_word theta hn side first lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund_read large left anchored (by omega)
  · by_cases early : h<2689
    · simpa only [spatialLimit,ite_eq_left early] using spatialAt_total_early h
    · simpa only [spatialLimit,ite_eq_right early] using spatialAt_total_late (le_of_not_gt early)

theorem verified {n : ℕ} (lo : 2^2677≤(n+1)^2-1) (hi : (n+1)^2-1<2^2722) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

theorem verified_integer {n : ℕ} (lo : Nat.sqrt (2^2677)≤ n) (hi : n<Nat.sqrt (2^2722)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 2677 2722).mpr ⟨lo,hi⟩
  exact verified lower upper

#print axioms verified
#print axioms verified_integer

end OppermannP2.D9Terminal.H2677
