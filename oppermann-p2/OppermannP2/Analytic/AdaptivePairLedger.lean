import OppermannP2.Analytic.AdaptivePairLedgerData

/-! Disjoint collection of the 614 checked candidate refunds and seventeen
physical boxes in the first D9 cell. -/

namespace OppermannP2.AdaptivePairLedger

open Finset LegendreP2
open AdaptivePairCandidates (entry rectangle)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed.FirstD9Pairs (table)
open FineD9 (ledgerBits ledgerPairs primePairBit pairLedgerWord)
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveFirstLedger (RefundBound)

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

open FirstD9PhysicalRefund (boxWord)
open FineD9 (quarterBitWord physicalBitWord localFineWord_eq)

private noncomputable def price (b : ℕ×ℕ) : ℕ :=
  max (max (quarterBitWord 3945 0 190 1957 955 252 b table)
    (physicalBitWord 3945 0 190 1957 955 252 b table)) (analyticWord b)

private theorem analytic_le_price (b : ℕ×ℕ) : analyticWord b ≤ price b :=
  le_max_right _ _

private theorem physical_le_price (p q : ℕ) : boxWord p q ≤ price (p,q) := by
  have priceEq : boxWord p q = max
      (quarterBitWord 3945 0 190 1957 955 252 (p,q) table)
      (physicalBitWord 3945 0 190 1957 955 252 (p,q) table) := by
    unfold boxWord
    rw [localFineWord_eq]
  exact priceEq.le.trans (le_max_left _ _)

private theorem sum_lower {s t u : Finset (ℕ×ℕ)} {a p f : ℕ×ℕ → ℕ}
    (disjoint : Disjoint s t) (included : s ∪ t ⊆ u)
    (ha : ∀ b ∈ s, a b ≤ f b) (hp : ∀ b ∈ t, p b ≤ f b) :
    (∑ b ∈ s, a b) + (∑ b ∈ t, p b) ≤ ∑ b ∈ u, f b := by
  calc
    _ ≤ (∑ b ∈ s, f b) + (∑ b ∈ t, f b) :=
      Nat.add_le_add (sum_le_sum ha) (sum_le_sum hp)
    _ = ∑ b ∈ s ∪ t, f b := (sum_union disjoint).symm
    _ ≤ _ := sum_le_sum_of_subset (f := f) included

private theorem ledger_as_sum :
    pairLedgerWord 3945 0 190 1957 955 252 table analyticWord =
      ∑ b ∈ ledgerBits 1957 955, price b := rfl

private structure CheckedBoxes where
  analytic : Finset (ℕ×ℕ)
  physical : Finset (ℕ×ℕ)
  region : Finset (ℕ×ℕ)
  disjoint : Disjoint analytic physical
  included : analytic ∪ physical ⊆ region
  analyticSum : (∑ b ∈ analytic, analyticWord b) = 320705403391
  physicalSum : (∑ b ∈ physical, boxWord b.1 b.2) = 6969263148
  region_eq : region = ledgerBits 1957 955

/-- Keep sums over the verified box sets symbolic during kernel conversion. -/
private noncomputable opaque checkedBoxes : CheckedBoxes :=
  ⟨analyticBoxes, physicalBoxes, ledgerBits 1957 955, disjoint_boxes,
    union_subset analytic_in_ledger physical_in_ledger, analytic_sum, physical_sum, rfl⟩

private theorem physical_price_at (b : ℕ×ℕ) : boxWord b.1 b.2 ≤ price b := by
  rcases b with ⟨p,q⟩
  exact physical_le_price p q

private theorem checked_total :
    327674666539 =
      (∑ b ∈ checkedBoxes.analytic, analyticWord b) +
        ∑ b ∈ checkedBoxes.physical, boxWord b.1 b.2 :=
  (congrArg₂ (·+·) checkedBoxes.analyticSum checkedBoxes.physicalSum).symm

private theorem total_le_sum :
    (∑ b ∈ checkedBoxes.analytic, analyticWord b) +
      (∑ b ∈ checkedBoxes.physical, boxWord b.1 b.2) ≤
        ∑ b ∈ checkedBoxes.region, price b :=
  @sum_lower checkedBoxes.analytic checkedBoxes.physical checkedBoxes.region
    analyticWord (fun b => boxWord b.1 b.2) price
    checkedBoxes.disjoint checkedBoxes.included
    (fun b _ => analytic_le_price b) (fun b _ => physical_price_at b)

private theorem ledger_snapshot_eq :
    (∑ b ∈ checkedBoxes.region, price b) =
      pairLedgerWord 3945 0 190 1957 955 252 table analyticWord :=
  (congrArg (fun s : Finset (ℕ×ℕ) => ∑ b ∈ s, price b) checkedBoxes.region_eq).trans
    ledger_as_sum.symm

theorem ledgerWord_lower : 327674666539 ≤ pairLedgerWord 3945 0 190 1957 955 252 table analyticWord :=
  Eq.mp (congrArg (fun w : ℕ => 327674666539 ≤ w) ledger_snapshot_eq)
    (Nat.le_trans (Nat.le_of_eq checked_total) total_le_sum)

/-- All remaining inputs to this refund are the explicit spatial inequalities
for the 614 selected rectangles. -/
theorem refund_of_spatial (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hn : 2^48 ≤ n) (hA : 1 ≤ A) (height : 2^1956 ≤ ((n+1)^2-1)^4)
    (spatial : ∀ i : Fin 614,
      |rectangle n A (entry i)| ≤ AdaptiveWords.profileValue (entry i).spatial*halfTableVolume n 190) :
    RefundBound n A 327674666539 := by
  have larger := FirstD9PhysicalRefund.ledger_sound theta root hn hA height analyticWord (by
    intro b _
    by_cases hb : b ∈ analyticBoxes
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [analytic_at]
      exact AdaptivePairCandidates.candidate_sound theta root i.isLt (spatial i)
    · rw [analytic_eq_zero hb, Nat.cast_zero, zero_mul,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg (fun r _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))))
  have vol : 0 ≤ halfTableVolume n 190 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _)
      (BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  unfold RefundBound at larger ⊢
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ledgerWord_lower) (by norm_num : (0:ℝ) ≤ 955))
    vol).trans larger

#print axioms ledgerWord_lower
#print axioms refund_of_spatial

end OppermannP2.AdaptivePairLedger
