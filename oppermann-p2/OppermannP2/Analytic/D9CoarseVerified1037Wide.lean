import OppermannP2.Analytic.D9RunTable1037Wide
import OppermannP2.Analytic.D9TerminalNumbers1037Wide
import OppermannP2.Analytic.D9TerminalPairs1037Wide
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! One checked spatial table and one endpoint comparison cover both halves
throughout the binary height band [1037, 1038). -/

namespace OppermannP2.D9Terminal.H1037Wide

open Finset FineD9
open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff374 (replay_checked table_sound)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1037Wide
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000

theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=286) (runQuarter4_join 7229 88 256 30 _ _ _
    HalfTable.Packed.MiddleQuarter344.seed_checked replay_checked)

theorem endpoint_margin :
    (((rough 1037*initialWord (4*1038) 2042/scale:ℕ):ℤ) -
      ((8678339272671+124852443734+top 1037:ℕ):ℤ)-((1:ℕ):ℤ)+((396296776717:ℕ):ℤ)) =
      1594631839 := by
  decide +kernel

private theorem positive_height {h : ℕ} (first : 1037≤h) (last : h<1038) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2042/scale:ℕ):ℤ) -
      ((8678339272671+124852443734+top h:ℕ):ℤ)-dyadicSquareDebit (4*h) 374 scale+396296776717 := by
  have address_order : offset h ≤ offset 1037 := offset_antitone first
  have rough_bound : rough 1037 ≤ rough h := by
    rw [←rough_checked (by decide : 1037<1038),←rough_checked last]
    exact Nat.sub_le_sub_left (ordered_table false _ _ address_order (by decide)) _
  have top_bound : top h ≤ top 1037 :=
    topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7107) (first:=1037) (h:=h)
      (Y:=2042) (split:=490) ordered_table (by rfl) first (by decide) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*1037≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1037) 374 scale≤1)
  exact integer_margin_of_right last rough_bound top_bound square_bound
    (show (0:ℤ)<_ by rw [endpoint_margin]; decide)

theorem verified_height {n h : ℕ} (first : 1037≤h) (last : h<1038)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have anchored : 2^4148≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 4148≤4*h by omega)).trans raw
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have markLower : 2^4148≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=374) (Y:=2042) («width»:=28913) (offset:=offset h) (split:=490)
    (F:=396296776717) (B:=rough h) (H:=8678339272671) (S:=124852443734) (T:=top h)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic runSpatial
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_checked last).ge harmonic_exact.le runSpatial_total.le (top_checked last) (positive_height first last)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((2042-1)/4) := by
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

theorem verified {n : ℕ} (lo : 2^1037≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1038) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms endpoint_margin
#print axioms verified

end OppermannP2.D9Terminal.H1037Wide
