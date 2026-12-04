import OppermannP2.Analytic.FirstD9PairWords
import OppermannP2.Analytic.AdaptiveFirstLedger

/-! Read the certified quarter and fine pair tiles as an actual refund
in the first D9 cell. -/

namespace OppermannP2.FirstD9PhysicalRefund

open Finset LegendreP2 FineD9
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed.FirstD9Pairs (table table_sound)
open AdaptiveFirstLedger (RefundBound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem fine_cutoff {bit i : ℕ×ℕ} (h : i ∈ physicalBitTiles 3945 0 190 1957 955 252 bit) :
    191 ≤ pairCutoff i.1 ∧ pairCutoff i.1 ≤ 252 := by
  have xy : i ∈ Ico 760 1008 ×ˢ Ico 760 3820 := (mem_filter.mp (mem_filter.mp h).1).1
  obtain ⟨lo, hi⟩ := mem_Ico.mp (mem_product.mp xy).1
  unfold pairCutoff rangePairCutoff
  omega

private theorem quarter_cutoff {bit i : ℕ×ℕ} (h : i ∈ quarterBitTiles 3945 0 190 1957 955 252 bit) :
    191 ≤ i.1+1 ∧ i.1+1 ≤ 252 := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp (mem_product.mp (mem_filter.mp h).1).1
  exact ⟨Nat.succ_le_succ ((le_max_left _ _).trans lo), (lt_min_iff.mp hi).1⟩

/-- Any analytic bound on the same boxes can be combined with both
certified physical meshes. -/
theorem ledger_sound (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hn : 2^48 ≤ n) (hA : 1 ≤ A) (height : 2^1956 ≤ ((n+1)^2-1)^4) (analytic : (ℕ×ℕ) → ℕ)
    (anal : ∀ bit ∈ ledgerBits 1957 955,
      (analytic bit:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ) *
        ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = bit,
          SieveMass.pairRefundMass n A 1957 955 r) :
    RefundBound n A (pairLedgerWord 3945 0 190 1957 955 252 table analytic) :=
  pairLedgerWord_sound (width := 3945) (offset := 0) (z := 190) (top := 252)
    theta root ((by decide : 2 ≤ (2:ℕ)^48).trans hn) hA (by decide) (by decide) (by decide) table
    (fun _ _ _ hi => table_sound theta root hn height (fine_cutoff hi).1 (fine_cutoff hi).2)
    (fun _ _ _ hi => table_sound theta root hn height (quarter_cutoff hi).1 (quarter_cutoff hi).2) analytic anal

private theorem box_subset : Ico 47 63 ×ˢ Ico 47 108 ⊆ ledgerBits 1957 955 := by
  change Ico 47 63 ×ˢ Ico 47 108 ⊆ range 251 ×ˢ range 251
  intro i hi
  obtain ⟨p,q⟩ := mem_product.mp hi
  exact mem_product.mpr ⟨mem_range.mpr ((mem_Ico.mp p).2.trans (by decide)),
    mem_range.mpr ((mem_Ico.mp q).2.trans (by decide))⟩

private theorem word_le_full : word ≤ pairLedgerWord 3945 0 190 1957 955 252 table (fun _ => 0) := by
  let price := fun i : ℕ×ℕ => max (quarterBitWord 3945 0 190 1957 955 252 i table)
    (physicalBitWord 3945 0 190 1957 955 252 i table)
  have index : word = ∑ i ∈ Ico 47 63 ×ˢ Ico 47 108, boxWord i.1 i.2 := by
    unfold word rowChunk
    exact (sum_product (Ico 47 63) (Ico 47 108) (fun i : ℕ×ℕ => boxWord i.1 i.2)).symm
  have cropped : word = ∑ i ∈ Ico 47 63 ×ˢ Ico 47 108, price i := by
    rw [index]
    apply sum_congr rfl
    rintro ⟨p,q⟩ _
    simp only [boxWord, price, localFineWord_eq]
  have full : pairLedgerWord 3945 0 190 1957 955 252 table (fun _ => 0) =
      ∑ i ∈ ledgerBits 1957 955, price i := by
    unfold pairLedgerWord price
    apply sum_congr rfl
    intro i _
    exact max_eq_left (Nat.zero_le _)
  rw [cropped, full]
  exact sum_le_sum_of_subset box_subset

/-- A checked lower readout gives a physical refund in either half. -/
theorem refund_of_readout (theta : Theta4) (root : ThetaRoot) {n A w : ℕ}
    (hn : 2^48 ≤ n) (hA : 1 ≤ A) (height : 2^1956 ≤ ((n+1)^2-1)^4) (cert : w ≤ word) :
    RefundBound n A w := by
  have checked := ledger_sound theta root hn hA height (fun _ => 0) (by
    intro _ _
    simp only [Nat.cast_zero, zero_mul]
    apply mul_nonneg (Nat.cast_nonneg _)
    exact sum_nonneg (fun r _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..)))
  have volume : 0 ≤ halfTableVolume n 190 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _)
      (BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  unfold RefundBound at checked ⊢
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cert.trans word_le_full)) (by norm_num : (0:ℝ) ≤ 955))
    volume).trans checked

end OppermannP2.FirstD9PhysicalRefund
