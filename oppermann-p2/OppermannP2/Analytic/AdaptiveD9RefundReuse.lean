import OppermannP2.Analytic.AdaptivePairD6DecayIterated
import OppermannP2.Analytic.AdaptiveSecondD9Ledger

/-! The reduced spatial debit on the analytic pair boxes increases the
certified refund for higher cells. -/

namespace OppermannP2.AdaptiveD9RefundReuse

open Finset LegendreP2 SievePointwise
open DyadicPrimeMass (boundary)
open SievePointwise (refund)
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open AdaptivePairCandidates (entry all_checked rectangle)
open AdaptivePairHarmonic (box cut gap)
open AdaptivePairLedger (bit analyticBoxes physicalBoxes analytic_in_ledger physical_in_ledger
  disjoint_boxes physical_sum)
open FirstD9PhysicalRefund (boxWord)
open FineD9 (ledgerBits ledgerPairs primePairBit pairLedgerWord quarterBitWord physicalBitWord localFineWord_eq)
open HalfTable.Packed.FirstD9Pairs (table)
open private AdaptivePairLedger.bit_injective from OppermannP2.Analytic.AdaptivePairLedgerData
open private AdaptivePairLedger.sum_lower from OppermannP2.Analytic.AdaptivePairLedger
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

def pairWord (k i : ℕ) : ℕ :=
  let c := entry i
  AdaptivePairWord.refundWord c.harmonic c.error (BrunBudget.scaleWord c.spatial (15^k) (16^k)) (gap c.p c.q)

private theorem pair_sound (theta : Theta4) (root : ThetaRoot) {n A i k : ℕ}
    (height : 2^(1956+k) ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) :
    let c := entry i
    (pairWord k i:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ) *
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = (c.p,c.q),
        SieveMass.pairRefundMass n A 1957 955 r := by
  dsimp only
  let c := entry i
  obtain ⟨lo, hi, pq, qmax, lane, efit, harmonic, err, _⟩ : AdaptivePairCandidates.checked c :=
    all_checked fit
  have h : cut c.p + cut c.q ≤ 1002 := by unfold cut; omega
  have coef := AdaptivePairError.lower_harmonic root c.penalty16 lo hi lane
  rw [← err] at coef
  have sound := AdaptivePairWord.credit_of_bounds (n := n) (A := A)
    (h := c.harmonic) (s := BrunBudget.scaleWord c.spatial (15^k) (16^k)) (box c.p c.q)
    (AdaptivePairHarmonic.ordered lo pq) (AdaptivePairHarmonic.before_cut lo)
    (AdaptivePairHarmonic.gap_le lo pq h)
    (AdaptivePairError.brackets root c.penalty16 lo hi) coef efit
    (by rw [harmonic]; exact AdaptivePairHarmonic.word_sound theta root lo pq)
    (AdaptivePairD6DecayIterated.spatial theta root height hA fit)
  exact sound.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (AdaptivePairHarmonic.subset_ledger lo pq qmax)
    (fun r _ _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..)))
    (Nat.cast_nonneg _))

def analyticWord (k : ℕ) (b : ℕ×ℕ) : ℕ := ∑ i ∈ (univ : Finset (Fin 614)) with bit i = b, pairWord k i

private theorem analytic_at (k : ℕ) (i : Fin 614) : analyticWord k (bit i) = pairWord k i := by
  have eq : ({t ∈ (univ : Finset (Fin 614)) | bit t = bit i}) = {i} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun equal => AdaptivePairLedger.bit_injective equal, congrArg bit⟩
  rw [analyticWord, eq, sum_singleton]

private theorem analytic_eq_zero {k : ℕ} {b : ℕ×ℕ} (outside : b ∉ analyticBoxes) : analyticWord k b = 0 := by
  unfold analyticWord
  apply sum_eq_zero
  intro i hi
  exact (outside (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)).elim

theorem analytic_as_range (k : ℕ) :
    ∑ b ∈ analyticBoxes, analyticWord k b = ∑ i ∈ range 614, pairWord k i := by
  rw [analyticBoxes, sum_image AdaptivePairLedger.bit_injective.injOn]
  rw [sum_congr rfl (fun i _ => analytic_at k i)]
  exact Fin.sum_univ_eq_sum_range (fun i => pairWord k i) 614

private noncomputable def price (k : ℕ) (b : ℕ×ℕ) : ℕ :=
  max (max (quarterBitWord 3945 0 190 1957 955 252 b table)
    (physicalBitWord 3945 0 190 1957 955 252 b table)) (analyticWord k b)

private theorem physical_le_price (k p q : ℕ) : boxWord p q ≤ price k (p,q) := by
  have priceEq : boxWord p q = max
      (quarterBitWord 3945 0 190 1957 955 252 (p,q) table)
      (physicalBitWord 3945 0 190 1957 955 252 (p,q) table) := by
    unfold boxWord
    rw [localFineWord_eq]
  exact priceEq.le.trans (le_max_left _ _)

private theorem ledger_as_sum (k : ℕ) :
    pairLedgerWord 3945 0 190 1957 955 252 table (analyticWord k) =
      ∑ b ∈ ledgerBits 1957 955, price k b := rfl

private structure CheckedBoxes where
  analytic : Finset (ℕ×ℕ)
  physical : Finset (ℕ×ℕ)
  region : Finset (ℕ×ℕ)
  disjoint : Disjoint analytic physical
  included : analytic ∪ physical ⊆ region
  analytic_eq : analytic = analyticBoxes
  physicalSum : (∑ b ∈ physical, boxWord b.1 b.2) = 6969263148
  region_eq : region = ledgerBits 1957 955

private noncomputable opaque checkedBoxes : CheckedBoxes :=
  ⟨analyticBoxes, physicalBoxes, ledgerBits 1957 955, disjoint_boxes,
    union_subset analytic_in_ledger physical_in_ledger, rfl, physical_sum, rfl⟩

private theorem total_le_sum (k : ℕ) :
    (∑ b ∈ checkedBoxes.analytic, analyticWord k b) + (∑ b ∈ checkedBoxes.physical, boxWord b.1 b.2)
      ≤ ∑ b ∈ checkedBoxes.region, price k b :=
  @AdaptivePairLedger.sum_lower checkedBoxes.analytic checkedBoxes.physical checkedBoxes.region
    (analyticWord k) (fun b => boxWord b.1 b.2) (price k) checkedBoxes.disjoint checkedBoxes.included
    (fun _ _ => le_max_right _ _) (fun b _ => physical_le_price k b.1 b.2)

private theorem ledger_snapshot_eq (k : ℕ) :
    (∑ b ∈ checkedBoxes.region, price k b) =
      pairLedgerWord 3945 0 190 1957 955 252 table (analyticWord k) :=
  (congrArg (fun s : Finset (ℕ×ℕ) => ∑ b ∈ s, price k b) checkedBoxes.region_eq).trans
    (ledger_as_sum k).symm

theorem ledgerWord_lower {k w : ℕ}
    (cert : w ≤ (∑ i ∈ range 614, pairWord k i) + 6969263148) :
    w ≤ pairLedgerWord 3945 0 190 1957 955 252 table (analyticWord k) := by
  have exact_total :
      (∑ i ∈ range 614, pairWord k i) + 6969263148 =
        (∑ b ∈ checkedBoxes.analytic, analyticWord k b) +
          (∑ b ∈ checkedBoxes.physical, boxWord b.1 b.2) := by
    apply congrArg₂ (·+·)
    · exact ((congrArg (fun S : Finset (ℕ×ℕ) => ∑ b ∈ S, analyticWord k b)
        checkedBoxes.analytic_eq).trans (analytic_as_range k)).symm
    · exact checkedBoxes.physicalSum.symm
  exact Eq.mp (congrArg (fun x : ℕ => w ≤ x) (ledger_snapshot_eq k))
    ((cert.trans_eq exact_total).trans (total_le_sum k))

def RefundBound (J Y n A word : ℕ) : Prop :=
  (word:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*
    ∑ m ∈ halfSupport n A (boundary 190), halfTent n A m*refund J Y m

private theorem rescale {J Y n A w : ℕ} (extra : Y+1002 ≤ J)
    (prior : AdaptiveFirstLedger.RefundBound n A w) :
    RefundBound J Y n A (w*955/Y) := by
  have directed : ((w*955/Y:ℕ):ℝ)*Y ≤ (w:ℝ)*955 := by
    exact_mod_cast Nat.div_mul_le_self (w*955) Y
  have exactGap : (Y:ℝ)+1002 ≤ J := by exact_mod_cast extra
  have more (m : ℕ) : refund 1957 955 m ≤ refund J Y m := by
    unfold refund
    generalize m.primeFactorsList.dedup = ps
    cases ps with
    | nil => exact le_refl _
    | cons p qs =>
      induction qs with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (max_le_max (le_refl _) (by linarith)) ih
  unfold RefundBound AdaptiveFirstLedger.RefundBound at *
  refine ((mul_le_mul_of_nonneg_right directed (HalfTable.halfTableVolume_nonneg n 190)).trans prior).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (more m) (show 0 ≤ halfTent n A m from le_max_left ..))
    (Nat.cast_nonneg _)

/-- The old 614 analytic boxes with reduced spatial words and the old
17 physical boxes supply this larger refund in both half intervals. -/
theorem refund_bound (theta : Theta4) (root : ThetaRoot) {n A k J Y w : ℕ}
    (height : 2^(1956+k) ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1))
    (extra : Y+1002 ≤ J) (cert : w ≤ (∑ i ∈ range 614, pairWord k i) + 6969263148) :
    RefundBound J Y n A (w*955/Y) := by
  have before : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans height
  have hn := WeightedFirstMarked.enough48 before
  have positive : 1 ≤ A := by
    have np : 0 < n := (by decide : 0 < (2:ℕ)^48).trans_le hn
    rcases hA with rfl | rfl <;> exact Nat.succ_le_of_lt (by positivity)
  have key : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have oldScore : (2:ℕ)^1956 ≤ ((n+1)^2-1)^4 :=
    Eq.mpr (congrArg (fun x : ℕ => (2:ℕ)^1956 ≤ x^4) key) before
  have larger := FirstD9PhysicalRefund.ledger_sound theta root hn positive oldScore (analyticWord k) (by
    intro b _
    by_cases hb : b ∈ analyticBoxes
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [analytic_at k]
      exact pair_sound theta root height hA i.isLt
    · rw [analytic_eq_zero hb, Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg (fun r _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))))
  have raw : AdaptiveFirstLedger.RefundBound n A w := by
    unfold AdaptiveFirstLedger.RefundBound at larger ⊢
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ledgerWord_lower cert)) (by norm_num : (0:ℝ) ≤ 955))
      (HalfTable.halfTableVolume_nonneg n 190)).trans larger
  exact rescale extra raw

end OppermannP2.AdaptiveD9RefundReuse
