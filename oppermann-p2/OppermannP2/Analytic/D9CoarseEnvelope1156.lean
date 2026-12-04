import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9TerminalNumbers1156
import OppermannP2.HalfTableHighD3Monotone

/-! One profile and three endpoint comparisons cover heights 1156 through 1167. -/

namespace OppermannP2.D9Terminal.H1156

open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1156

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (runQuarter4_join 7229 88 320 59 _ _ _
    HalfTable.Packed.MiddleQuarter408.seed_checked HalfTable.Packed.TerminalCutoff467.replay_checked)

private theorem from_endpoints {first past h : ℕ} (anchor : 1156 ≤ first) (left : first ≤ h)
    (right : h < past) (stop : past ≤ 1168)
    (positive : (0:ℤ) < ((rough first*initialWord (4*past) 2280/scale:ℕ):ℤ) -
      ((8316175759542+84892337745+top first:ℕ):ℤ)-1+130287631562) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2280/scale:ℕ):ℤ) -
      ((8316175759542+spatialLimit h+top h:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 467 scale+130287631562 := by
  have address_order : offset h ≤ offset first := offset_antitone left
  have rough_bound : rough first ≤ rough h := by
    rw [←rough_checked (by omega : first<1168),←rough_checked (by omega : h<1168)]
    exact Nat.sub_le_sub_left (ordered_table false _ _ address_order (by unfold offset; omega)) _
  have top_bound : top h ≤ top first :=
    topRead_le_at_left (words:=physical) (known:=rfl) ordered_table left
      (by unfold offset; omega) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*1156 ≤ 4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1156) 467 scale≤1)
  exact integer_margin_of_right right rough_bound top_bound square_bound positive

theorem positive_height_at_ends {h : ℕ} (first : 1156 ≤ h) (last : h<1168) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2280/scale:ℕ):ℤ) -
      ((8316175759542+spatialLimit h+top h:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 467 scale+130287631562 := by
  by_cases early : h < 1166
  · exact from_endpoints (first:=1156) (past:=1166) (by decide) first early (by decide) (by decide +kernel)
  by_cases middle : h < 1167
  · exact from_endpoints (first:=1166) (past:=1167) (by decide) (le_of_not_gt early) middle (by decide)
      (by decide +kernel)
  exact from_endpoints (first:=1167) (past:=1168) (by decide) (le_of_not_gt middle) last (by decide)
    (by decide +kernel)

#print axioms positive_height_at_ends

end OppermannP2.D9Terminal.H1156
