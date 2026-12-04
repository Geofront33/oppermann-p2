import OppermannP2.Analytic.D9CoarseVerified829
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.HalfTableHighD3Monotone

/-! Reuse the height 829 table, spatial charge, and refund in the next
three height units. Only one new margin comparison is needed. -/

namespace OppermannP2.D9Terminal.H829

open Finset
open HalfTable (scale AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff336 (replay_checked)
open FineD9 (initialWord markedBitWords)
open SievePointwise (dyadicSquareDebit)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 18000

private def lowerTail : ℕ := packedLowerTail% physical,5556
private def upperTail : ℕ := packedUpperTail% physical,7101
private def newRough (h : ℕ) : ℕ := roughRead lowerTail 5556 h
private def newTop (h : ℕ) : ℕ := topRead upperTail 7101 h 1628 386

private theorem base_rough_checked :
    scale-expandQuarter physical false (offset 830)=newRough 830 :=
  rough_eq (words:=physical) (tail:=lowerTail) (start:=5556) (h:=830) (by rfl) (by decide)

private theorem new_top_checked {h : ℕ} (last : h<833) :
    (∑ i∈Ico 386 407,markedBitWords (expandQuarter physical) (offset h) 336 1628 i)≤newTop h :=
  top_le (words:=physical) (tail:=upperTail) (start:=7101) (h:=h) (z:=336) (Y:=1628) (split:=386)
    (by rfl) (by unfold offset; omega) (by decide)

theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=248) (runQuarter4_join 7229 88 192 56 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

theorem next_endpoint_margin :
    (((newRough 830*initialWord (4*833) 1628/scale:ℕ):ℤ) -
      ((8310965716090+53994803905+newTop 830:ℕ):ℤ)-((1:ℕ):ℤ)+((132917665224:ℕ):ℤ)) = 2929791776 := by
  decide +kernel

theorem verified_next_height {n h : ℕ} (first : 830≤h) (last : h<833)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have address_order : offset h≤offset 830 := offset_antitone first
  have rough_bound : newRough 830 ≤ scale-expandQuarter physical false (offset h) :=
    base_rough_checked.ge.trans (Nat.sub_le_sub_left (ordered_table false _ _ address_order (by decide)) _)
  have top_bound : newTop h≤newTop 830 :=
    topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7101) (first:=830) (h:=h)
      (Y:=1628) (split:=386) ordered_table (by rfl) first (by decide) (by unfold offset; omega)
  have square_bound := square_debit_le_at_left (show 4*830≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*830) 336 scale≤1)
  apply verified_height_of_readouts (by omega) last lo hi rough_bound ((new_top_checked last).trans top_bound)
  change (0:ℤ)<((newRough 830*initialWord (4*(h+1)) 1628/scale:ℕ):ℤ) -
    ((8310965716090+53994803905+newTop 830:ℕ):ℤ)-dyadicSquareDebit (4*h) 336 scale+132917665224
  exact integer_margin_of_right last le_rfl le_rfl square_bound
    (show (0:ℤ)<_ by rw [next_endpoint_margin]; decide)

theorem verified_through833 {n : ℕ} (lo : 2^829≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^833) : HoldsAt n := by
  by_cases old : (n+1)^2-1<2^830
  · exact verified lo old
  exact of_binary_height_cells (fun _ => verified_next_height) (le_of_not_gt old) hi

#print axioms next_endpoint_margin
#print axioms verified_through833

end OppermannP2.D9Terminal.H829
