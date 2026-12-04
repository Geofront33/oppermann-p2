import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9TerminalNumbers1259
import OppermannP2.HalfTableHighD3Monotone

/-! Recheck the whole height-1259 band with a single pair of margin tests. -/

namespace OppermannP2.D9Terminal.H1259

open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1259

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (runQuarter4_join 7229 88 448 16 _ _ _
    HalfTable.Packed.MiddleQuarter536.seed_checked HalfTable.Packed.TerminalCutoff552.replay_checked)

private theorem rough_left : rough 1259=8751826559141 := by decide +kernel
private theorem top_left : top 1259=71407747409 := by decide +kernel

private theorem rough_bound {h : ℕ} (first : 1259 ≤ h) (last : h<1265) : 8751826559141 ≤ rough h := by
  rw [←rough_left,←rough_checked (h:=1259) (by decide),←rough_checked last]
  exact Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone first) (by decide)) _

private theorem top_bound {h : ℕ} (first : 1259 ≤ h) (last : h<1265) : top h ≤ 71407747409 := by
  have compare : top h ≤ top 1259 :=
    topRead_le_at_left (words:=physical) (known:=rfl) ordered_table first (by decide) (by
      unfold offset
      omega)
  exact compare.trans_eq top_left

private theorem margin_at_left :
    43347255817 < envelopeMargin 8751826559141 2448 1259 8121638311194
      71407747409 1 38555952707 39175869961 453 0 := by
  norm_num [envelopeMargin,envelopeRatio]

private theorem margin_at_right :
    278780030 < envelopeMargin 8751826559141 2448 1259 8121638311194
      71407747409 1 38555952707 39175869961 453 (5:ℕ) := by
  norm_num [envelopeMargin,envelopeRatio,Real.rpow_natCast]

theorem margin_at_ends {h : ℕ} (first : 1259 ≤ h) (last : h<1265) :
    (278780030:ℤ) < ((rough h*initialWord (4*(h+1)) 2448/scale:ℕ):ℤ) -
      ((8121638311194+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 552 scale+38555952707 := by
  have fixed := integer_margin_of_endpoints (h:=h) (last:=1264) (reserve:=278780030) first (by omega)
    (by decide) (by omega) (by decide) (by decide)
    ((by norm_num : (278780030:ℝ)≤43347255817).trans_lt margin_at_left) margin_at_right
  change (278780030:ℤ) < ((8751826559141*initialWord (4*(h+1)) 2448/scale:ℕ):ℤ) -
    ((8121638311194+spatialLimit h+71407747409:ℕ):ℤ) - 1+38555952707 at fixed
  have rough_pay : (8751826559141*initialWord (4*(h+1)) 2448/scale:ℕ) ≤
      rough h*initialWord (4*(h+1)) 2448/scale :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (rough_bound first last))
  have gross : ((8751826559141*initialWord (4*(h+1)) 2448/scale:ℕ):ℤ) ≤
      ((rough h*initialWord (4*(h+1)) 2448/scale:ℕ):ℤ) := by exact_mod_cast rough_pay
  have marked : ((8121638311194+spatialLimit h+top h:ℕ):ℤ) ≤
      ((8121638311194+spatialLimit h+71407747409:ℕ):ℤ) :=
    Int.ofNat_le.mpr (Nat.add_le_add_left (top_bound first last) _)
  have square_word := square_debit_le_at_left (show 4*1259≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1259) 552 scale≤1)
  have squares : (dyadicSquareDebit (4*h) 552 scale:ℤ) ≤ 1 := by exact_mod_cast square_word
  exact fixed.trans_le (add_le_add (sub_le_sub (sub_le_sub gross marked) squares) le_rfl)

theorem positive_height_at_ends {h : ℕ} (first : 1259 ≤ h) (last : h<1265) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2448/scale:ℕ):ℤ) -
      ((8121638311194+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 552 scale+38555952707 :=
  (by decide : (0:ℤ)<278780030).trans (margin_at_ends first last)

#print axioms margin_at_ends
#print axioms positive_height_at_ends

end OppermannP2.D9Terminal.H1259
