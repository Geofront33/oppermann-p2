import OppermannP2.Analytic.D9RunTable1014Wide
import OppermannP2.Analytic.D9TerminalNumbers1014Wide
import OppermannP2.Analytic.D9TerminalPairs1014Wide
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! One checked spatial table and one endpoint comparison cover both halves
throughout the binary height band [1014, 1015). -/

namespace OppermannP2.D9Terminal.H1014Wide

open Finset FineD9
open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff374 (replay_checked table_sound)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1014Wide
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000

theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=286) (runQuarter4_join 7229 88 256 30 _ _ _
    HalfTable.Packed.MiddleQuarter344.seed_checked replay_checked)

theorem endpoint_margin :
    (((rough 1014*initialWord (4*1015) 1998/scale:ℕ):ℤ) -
      ((8593637891459+150138261828+top 1014:ℕ):ℤ)-((1:ℕ):ℤ)+((333156555926:ℕ):ℤ)) =
      1712972551 := by
  decide +kernel

private theorem positive_height {h : ℕ} (first : 1014≤h) (last : h<1015) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 1998/scale:ℕ):ℤ) -
      ((8593637891459+150138261828+top h:ℕ):ℤ)-dyadicSquareDebit (4*h) 374 scale+333156555926 := by
  have address_order : offset h ≤ offset 1014 := offset_antitone first
  have rough_bound : rough 1014 ≤ rough h := by
    rw [←rough_checked (by decide : 1014<1015),←rough_checked last]
    exact Nat.sub_le_sub_left (ordered_table false _ _ address_order (by decide)) _
  have top_bound : top h ≤ top 1014 :=
    topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7109) (first:=1014) (h:=h)
      (Y:=1998) (split:=479) ordered_table (by rfl) first (by decide) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*1014≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1014) 374 scale≤1)
  exact integer_margin_of_right last rough_bound top_bound square_bound
    (show (0:ℤ)<_ by rw [endpoint_margin]; decide)

theorem verified_height {n h : ℕ} (first : 1014≤h) (last : h<1015)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have anchored : 2^4056≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 4056≤4*h by omega)).trans raw
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have markLower : 2^4056≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=374) (Y:=1998) («width»:=28913) (offset:=offset h) (split:=479)
    (F:=333156555926) (B:=rough h) (H:=8593637891459) (S:=150138261828) (T:=top h)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic runSpatial
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_checked last).ge harmonic_exact.le runSpatial_total.le (top_checked last) (positive_height first last)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1998-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (runSpatial_sound theta hn side markLower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund_read large left anchored (by omega)

theorem verified {n : ℕ} (lo : 2^1014≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1015) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms endpoint_margin
#print axioms verified

end OppermannP2.D9Terminal.H1014Wide
