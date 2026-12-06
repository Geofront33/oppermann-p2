import OppermannP2.Analytic.D8GroupedSpatial
import OppermannP2.Analytic.D8RefundAssembly

/-! From common group moments to the total D8 lower bound. This turns
the spatial Cauchy–Schwarz bound into a signed refund without reading a
separate integer price for every rectangle. -/

namespace OppermannP2.D8GroupedRefund

open Finset
open scoped Classical
open D8GroupedSpatial (boxPrice groupPrice)
open FineD9 (ledgerPairs primePairBit)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open SievePointwise (halfSupport refund)
open private event charge from OppermannP2.Analytic.D8MixedRefund

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 500000

/-- A common left prime bit and product bit, with their chosen columns. -/
structure Group where
  left : ℕ
  productBit : ℕ
  columns : Finset ℕ
  deriving DecidableEq

def Group.keys (g : Group) : Finset (ℕ×ℕ) :=
  g.columns.image (fun q => (g.left,q))

/-- The integer score weight of the full and boundary masses is
four times the total spatial multiplier. -/
def weight (gain : ℕ → ℝ) (q : ℕ) : ℝ := 4*gain q+30

/-- A group retains its harmonic sum and pays its spatial price once. -/
def groupCredit (Z a : ℕ) (g : Group) (gain harmonic : ℕ → ℝ) (eta : ℕ → ℕ → ℝ) : ℝ :=
  (∑ q ∈ g.columns, harmonic q) -
    groupPrice Z a g.left g.productBit g.columns (weight gain) eta/4

/-- The grouped price dominates the sum of the individual spatial
debits, with exactly the weight incurred by the thirty side slices. -/
theorem groupCredit_le (Z a : ℕ) (g : Group) (gain harmonic : ℕ → ℝ) (eta : ℕ → ℕ → ℝ)
    (gn : ∀ q, 0 ≤ gain q) (en : ∀ q k, 0 ≤ eta q k) :
    groupCredit Z a g gain harmonic eta ≤
      ∑ q ∈ g.columns,
        (harmonic q - (gain q+15/2)*boxPrice Z a g.left q g.productBit (eta q)) := by
  have bounds := D8GroupedSpatial.sum_boxPrice_le Z a g.left g.productBit g.columns
    (weight gain) eta (fun q => by have := gn q; unfold weight; positivity) en
  have shift :
      (∑ q ∈ g.columns, (gain q+15/2)*boxPrice Z a g.left q g.productBit (eta q)) =
        (∑ q ∈ g.columns, weight gain q*boxPrice Z a g.left q g.productBit (eta q))/4 := by
    rw [sum_div]
    exact sum_congr rfl fun q _ => by unfold weight; ring
  unfold groupCredit
  rw [sum_sub_distrib, shift]
  linarith only [bounds]

/-- A disjoint family of groups and the same-bit boxes lower-bound
the original refund together. All cutoff choices enter by the
local signed box and same-bit bounds, not by the old D8 routes. -/
theorem grouped_refund {n A Z J Y a : ℕ} (hA : 1 ≤ A)
    (groups : Finset Group) (disjoint : (groups : Set Group).PairwiseDisjoint Group.keys)
    (off : ∀ g ∈ groups, ∀ q ∈ g.columns, g.left < q)
    (I : Finset ℕ) (cut : ∀ p ∈ I, boundary Z ≤ ((2:ℕ)^p:ℕ))
    (gain harmonic : Group → ℕ → ℝ) (eta : Group → ℕ → ℕ → ℝ)
    (gn : ∀ g ∈ groups, ∀ q, 0 ≤ gain g q)
    (en : ∀ g ∈ groups, ∀ q k, 0 ≤ eta g q k)
    (sameCredit : ℕ → ℝ)
    (offSound : ∀ g ∈ groups, ∀ q ∈ g.columns,
      (harmonic g q - (gain g q+15/2)*boxPrice Z a g.left q g.productBit (eta g q)) *
        halfTableVolume n Z ≤
        ∑ r ∈ ledgerPairs Z J Y with primePairBit r = (g.left,q),
          SieveMass.pairRefundMass n A J Y r)
    (sameSound : ∀ p ∈ I, sameCredit p * halfTableVolume n Z ≤
      ∑ m ∈ SieveMass.halfInterval n A, if event p m then halfTent n A m*charge J Y p else 0) :
    ((∑ g ∈ groups, groupCredit Z a g (gain g) (harmonic g) (eta g))+
      (∑ p ∈ I, sameCredit p))*halfTableVolume n Z ≤
      ∑ m ∈ halfSupport n A (boundary Z), halfTent n A m*refund J Y m := by
  let V := halfTableVolume n Z
  let boxes := groups.biUnion Group.keys
  let cells (b : ℕ×ℕ) := (ledgerPairs Z J Y).filter (fun r => primePairBit r = b)
  let mass (b : ℕ×ℕ) := ∑ r ∈ cells b, SieveMass.pairRefundMass n A J Y r
  have offBox b (hb : b ∈ boxes) : b.1 < b.2 := by
    obtain ⟨g, hg, within⟩ := mem_biUnion.mp hb
    obtain ⟨q, hq, rfl⟩ := mem_image.mp within
    exact off g hg q hq
  have vn : 0 ≤ V := by
    unfold V halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _)
      (LegendreP2.BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have groupEach g (hg : g ∈ groups) :
      groupCredit Z a g (gain g) (harmonic g) (eta g) * V ≤ ∑ b ∈ g.keys, mass b := by
    refine (mul_le_mul_of_nonneg_right (groupCredit_le Z a g _ _ _ (gn g hg) (en g hg)) vn).trans ?_
    rw [sum_mul, Group.keys,
      sum_image (show Set.InjOn (fun q : ℕ => (g.left,q)) (g.columns : Set ℕ) from
        fun _ _ _ _ eq => congrArg Prod.snd eq)]
    exact sum_le_sum (offSound g hg)
  have groupSum :
      (∑ g ∈ groups, groupCredit Z a g (gain g) (harmonic g) (eta g))*V ≤
        ∑ b ∈ boxes, mass b := by
    rw [sum_mul, show boxes = groups.biUnion Group.keys by rfl, sum_biUnion disjoint]
    exact sum_le_sum groupEach
  have sameSum : (∑ p ∈ I, sameCredit p)*V ≤ ∑ p ∈ I, ∑ m ∈ SieveMass.halfInterval n A,
      if event p m then halfTent n A m*charge J Y p else 0 := by
    rw [sum_mul]
    exact sum_le_sum sameSound
  rw [add_mul]
  exact (add_le_add groupSum sameSum).trans (D8RefundAssembly.ledger_sum hA boxes offBox I cut)

#print axioms groupCredit_le
#print axioms grouped_refund

end
end OppermannP2.D8GroupedRefund
