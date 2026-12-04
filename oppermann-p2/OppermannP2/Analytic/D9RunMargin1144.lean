import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9TerminalNumbers1144
import OppermannP2.HalfTableHighD3Monotone

namespace OppermannP2.D9Terminal.H1144

open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1144

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (runQuarter4_join 7229 88 320 54 _ _ _
    HalfTable.Packed.MiddleQuarter408.seed_checked HalfTable.Packed.TerminalCutoff462.replay_checked)

private theorem at_endpoint {first past h : ℕ} (anchor : 1144 ≤ first) (left : first ≤ h)
    (right : h<past) (stop : past ≤ 1154)
    (positive : (0:ℤ)<((rough first*initialWord (4*past) 2254/scale:ℕ):ℤ) -
      ((8316534437847+87064641671+top first:ℕ):ℤ)-1+131102771406) :
    (0:ℤ)<((rough h*initialWord (4*(h+1)) 2254/scale:ℕ):ℤ) -
      ((8316534437847+87064641671+top h:ℕ):ℤ)-dyadicSquareDebit (4*h) 462 scale+131102771406 := by
  have address_order : offset h ≤ offset first := offset_antitone left
  have rough_bound : rough first ≤ rough h := by
    rw [←rough_checked (by omega : first<1154),←rough_checked (by omega : h<1154)]
    exact Nat.sub_le_sub_left (ordered_table false _ _ address_order (by unfold offset; omega)) _
  have top_bound : top h ≤ top first := topRead_le_at_left (words:=physical) (known:=rfl) ordered_table left
      (by unfold offset; omega) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*1144 ≤ 4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*1144) 462 scale ≤ 1)
  exact integer_margin_of_right right rough_bound top_bound square_bound positive

theorem positive_run_margin {h : ℕ} (first : 1144 ≤ h) (last : h<1154) :
    (0:ℤ)<((rough h*initialWord (4*(h+1)) 2254/scale:ℕ):ℤ) -
      ((8316534437847+87064641671+top h:ℕ):ℤ)-dyadicSquareDebit (4*h) 462 scale+131102771406 := by
  by_cases prior0 : h<1153
  · exact at_endpoint (first:=1144) (past:=1153) (by decide) first prior0 (by decide) (by decide +kernel)
  exact at_endpoint (first:=1153) (past:=1154) (by decide) (le_of_not_gt prior0) last (by decide) (by decide +kernel)

#print axioms positive_run_margin

end OppermannP2.D9Terminal.H1144
