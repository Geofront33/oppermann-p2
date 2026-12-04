import OppermannP2.Analytic.D9CoarseScaled829
import OppermannP2.Analytic.D9TerminalPairsSmallBank829

/-! At height 835 the same marked ledger and aligned pair table have
enough room after reading the ten positive pair rows at the new offset. -/

namespace OppermannP2.D9Terminal.H829

open Finset BrunBudget
open HalfTable (scale)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open FineD9 (initialWord markedBitWords QuarterRectangle)
open SievePointwise (dyadicSquareDebit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def pairWords : Array ℕ :=
  #[40355474968,31962036740,24700726370,18495091435,13277893019,
    8991172299,5584817426,3016324245,1250188458,257538850]

private theorem pairRows_checked (i : Fin 10) :
    shortPairRow 336 835 3344 1628 124 i=pairWords[i.val]?.getD 0 := by
  fin_cases i <;> decide +kernel

private theorem pair_sum :
    147891263810≤∑ i∈range 10, shortPairRow 336 835 3344 1628 124 i := by
  have compare : (∑ i∈range 10, shortPairRow 336 835 3344 1628 124 i) =
      ∑ i∈range 10, pairWords[i]?.getD 0 := by
    apply sum_congr rfl
    intro i hi
    exact pairRows_checked ⟨i,mem_range.mp hi⟩
  rw [compare]
  decide +kernel

private def rough835 : ℕ := roughRead (packedLowerTail% physical,5550) 5550 835
private def upper835 : ℕ := topRead (packedUpperTail% physical,7095) 7095 835 1628 386

private theorem rough_bound :
    rough835 ≤ scale-expandQuarter physical false (offset 835) :=
  (show scale-expandQuarter physical false (offset 835)=rough835 from
    rough_eq (by rfl) (by decide)).ge

private theorem top_bound :
    (∑ i∈Ico 386 407,markedBitWords (expandQuarter physical) (offset 835) 336 1628 i) ≤ upper835 :=
  top_le (start:=7095) (by rfl) (by decide) (by decide)

private theorem space_bound : (∑ i∈Ico 84 386,spatialAt 835 i)≤11351009564 :=
  (spatialAt_total 835).trans (by decide +kernel)

theorem refund_endpoint_margin :
    (((rough835*initialWord (4*836) 1628/scale:ℕ):ℤ) -
      ((8310965716090+11351009564+upper835:ℕ):ℤ)-((1:ℕ):ℤ)+((147891263810:ℕ):ℤ)) =
      9033744192 := by decide +kernel

theorem verified_835 {n : ℕ} (lo : 2^835≤(n+1)^2-1) (hi : (n+1)^2-1<2^836) : HoldsAt n := by
  refine verified_height_of_books (h:=835) (F:=147891263810) (by decide) (by decide)
    lo hi rough_bound top_bound (spatialAt 835) space_bound ?_ ?_ ?_
  · intro _ _ hn side inside lower
    exact spatialAt_sound hn side (by decide) lower inside
  · intro _ hn left height
    apply shortPair_refund_read (h:=835) (J₀:=3344) (rows:=10) (cols:=124)
      hn left (by decide) (by decide) (by decide) (by decide) (by decide) height (by decide)
      (by decide) ?_ pair_sum
    intro i _ j _ _
    unfold offset QuarterRectangle.address gridBox endScore
    dsimp only
    omega
  · exact integer_margin_of_right (h:=835) (ceiling:=836) (by decide) le_rfl le_rfl
      (by decide +kernel : dyadicSquareDebit (4*835) 336 scale≤1)
      (show (0:ℤ)<_ by rw [refund_endpoint_margin]; decide)

theorem verified_through836 {n : ℕ} (lo : 2^829≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^836) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^835
  · exact verified_through835 lo earlier
  exact verified_835 (le_of_not_gt earlier) hi

#print axioms pair_sum
#print axioms refund_endpoint_margin
#print axioms verified_through836

end OppermannP2.D9Terminal.H829
