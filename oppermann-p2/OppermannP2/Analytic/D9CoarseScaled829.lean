import OppermannP2.Analytic.D9CoarseExtended829
import OppermannP2.Analytic.D9CoarseMarkedHeight

/-! The checked 829 marked ledger also applies at height 833.
The spatial charge shrinks by one common height factor. -/

namespace OppermannP2.D9Terminal.H829

open Finset BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open FineD9 (initialWord markedBitWords)
open SievePointwise (dyadicSquareDebit)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 18000

noncomputable def spatialAt (H i : ℕ) : ℕ := productWord (heightWord (H-829)) (spatial i)

theorem spatialAt_sound {n A i H : ℕ} (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : 829 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 84 386) :
    |halfTentRectangle n A (upperModuli 336 (level i)) (primesInBit anchor i) sieveSign (weight 1628)| ≤
      value (spatialAt H i)*halfTableVolume n 336 := by
  obtain ⟨valid,choices⟩ := method_checked hi
  have theta := CompactThetaCount.theta4
  apply marked_sound_height theta (by decide) hn side height score (show i∈anchor.bits from hi)
    valid (densityWord i) (methodRow i).method ?_ choices
  intro r hr
  have live : r < (level i+3)/4-2 := by
    have bound := (mem_Icc.mp hr).2
    unfold lastBit at bound
    omega
  have upper : level i ≤ 4*((level i+3)/4) := by omega
  exact modulus_count anchor (by decide) live upper physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

theorem spatialAt_total (H : ℕ) :
    (∑ i∈Ico 84 386,spatialAt H i) ≤ productWord (heightWord (H-829)) 53994803905+302 := by
  exact sum_height_words_le (Ico 84 386) spatial spatial_total_exact.le

private def lowerTail : ℕ := packedLowerTail% physical,5554
private def upperTail : ℕ := packedUpperTail% physical,7097
private def rough833 : ℕ := roughRead lowerTail 5554 833
private def upperMark (h : ℕ) : ℕ := topRead upperTail 7097 h 1628 386

private theorem top_bound {h : ℕ} (first : 833 ≤ h) (past : h<835) :
    (∑ i∈Ico 386 407,markedBitWords (expandQuarter physical) (offset h) 336 1628 i) ≤ upperMark 833 := by
  have read := top_le (words:=physical) (tail:=upperTail) (start:=7097) (h:=h) (z:=336) (Y:=1628) (split:=386)
    (by rfl) (by unfold offset; omega) (by decide)
  exact read.trans (topRead_le_at_left (words:=physical) (tail:=upperTail) (start:=7097) (first:=833) (h:=h)
    (Y:=1628) (split:=386) ordered_table (by rfl) first (by decide) (by unfold offset; omega))

private theorem rough_bound {h : ℕ} (first : 833 ≤ h) :
    rough833 ≤ scale-expandQuarter physical false (offset h) := by
  have at_first := rough_eq (words:=physical) (tail:=lowerTail) (start:=5554) (h:=833) (by rfl) (by decide)
  exact at_first.ge.trans (Nat.sub_le_sub_left (ordered_table false _ _ (offset_antitone first) (by decide)) _)

private theorem space_833 : (∑ i∈Ico 84 386,spatialAt 833 i) ≤ 19090046298 :=
  (spatialAt_total 833).trans (by decide +kernel)

theorem scaled_endpoint_margin :
    (((rough833*initialWord (4*835) 1628/scale:ℕ):ℤ) -
      ((8310965716090+19090046298+upperMark 833:ℕ):ℤ)-((1:ℕ):ℤ)+((132917665224:ℕ):ℤ)) =
      2920230413 := by decide +kernel

theorem verified_scaled_height {n h : ℕ} (first : 833 ≤ h) (past : h<835)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have square_bound := square_debit_le_at_left (show 4*833≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit (4*833) 336 scale≤1)
  refine verified_height_of_books (F:=132917665224) (by omega) (by omega) lo hi (rough_bound first) (top_bound first past)
    (spatialAt 833) space_833 ?_ ?_ ?_
  · intro _ _ hn side inside lower
    exact spatialAt_sound hn side (by decide)
      ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 first)).trans lower) inside
  · intro _ large left raw
    have anchorLower := (Nat.pow_le_pow_right (by decide) (show 3316≤4*h by omega)).trans raw
    exact refund_read large left anchorLower (by omega)
  · exact integer_margin_of_right past le_rfl le_rfl square_bound
      (show (0:ℤ)<_ by rw [scaled_endpoint_margin]; decide)

theorem verified_through835 {n : ℕ} (lo : 2^829≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^835) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^833
  · exact verified_through833 lo earlier
  exact of_binary_height_cells (fun _ => verified_scaled_height) (le_of_not_gt earlier) hi

#print axioms spatialAt_sound
#print axioms scaled_endpoint_margin
#print axioms verified_through835

end OppermannP2.D9Terminal.H829
