import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9TerminalNumbers1119
import OppermannP2.HalfTableHighD3Monotone

/-! One profile and two endpoint comparisons cover heights 1119 through 1128. -/

namespace OppermannP2.D9Terminal.H1119

open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1119

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (runQuarter4_join 7229 88 320 44 _ _ _
    HalfTable.Packed.MiddleQuarter408.seed_checked HalfTable.Packed.TerminalCutoff452.replay_checked)

private theorem from_endpoints {first past h reserve : ℕ} (anchor : 1119 ≤ first) (left : first ≤ h)
    (right : h < past) (stop : past ≤ 1129)
    (positive : (reserve:ℤ) < ((rough first*initialWord (4*past) 2206/scale:ℕ):ℤ) -
      ((8315470663278+87583473600+top first:ℕ):ℤ)-1+130534479801) :
    (reserve:ℤ) < ((rough h*initialWord (4*(h+1)) 2206/scale:ℕ):ℤ) -
      ((8315470663278+spatialLimit h+top h:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 452 scale+130534479801 := by
  have address_order : offset h ≤ offset first := offset_antitone left
  have rough_bound : rough first ≤ rough h := by
    rw [←rough_checked (by omega : first<1129),←rough_checked (by omega : h<1129)]
    exact Nat.sub_le_sub_left (ordered_table false _ _ address_order (by unfold offset; omega)) _
  have top_bound : top h ≤ top first :=
    topRead_le_at_left (words:=physical) (known:=rfl) ordered_table left
      (by unfold offset; omega) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*1119 ≤ 4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1119) 452 scale≤1)
  have squareWithReserve := Nat.add_le_add_right square_bound reserve
  have entry : (0:ℤ) < ((rough first*initialWord (4*past) 2206/scale:ℕ):ℤ) -
      ((8315470663278+87583473600+top first:ℕ):ℤ) - ((1+reserve:ℕ):ℤ)+130534479801 := by
    rw [Nat.cast_add (1:ℕ) reserve,Nat.cast_one]
    linarith only [positive]
  have result := integer_margin_of_right (harmonic:=8315470663278) (spatial:=87583473600)
    (Y:=2206) (refund:=130534479801) right rough_bound top_bound squareWithReserve entry
  simp only [Nat.cast_add (dyadicSquareDebit (4*h) 452 scale) reserve, Nat.cast_ofNat] at result
  unfold spatialLimit
  linarith only [result]

theorem uniform_margin_at_ends {h : ℕ} (first : 1119 ≤ h) (last : h<1129) :
    (14682588352:ℤ) < ((rough h*initialWord (4*(h+1)) 2206/scale:ℕ):ℤ) -
      ((8315470663278+spatialLimit h+top h:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 452 scale+130534479801 := by
  by_cases early : h < 1128
  · exact from_endpoints (first:=1119) (past:=1128) (by decide) first early (by decide) (by decide +kernel)
  exact from_endpoints (first:=1128) (past:=1129) (by decide) (le_of_not_gt early) last (by decide)
    (by decide +kernel)

theorem positive_height_at_ends {h : ℕ} (first : 1119 ≤ h) (last : h<1129) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2206/scale:ℕ):ℤ) -
      ((8315470663278+spatialLimit h+top h:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 452 scale+130534479801 :=
  (by decide : (0:ℤ)<14682588352).trans (uniform_margin_at_ends first last)

#print axioms uniform_margin_at_ends
#print axioms positive_height_at_ends

end OppermannP2.D9Terminal.H1119
