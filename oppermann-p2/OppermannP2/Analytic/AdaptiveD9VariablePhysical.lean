import OppermannP2.Analytic.AdaptiveD9PhysicalRepriced

/-! Read the existing physical pair bank at a varying sieve cutoff, and
combine each physical rectangle with any sharper analytic refund for it. -/

namespace OppermannP2.AdaptiveD9VariablePhysical

open Finset LegendreP2 FineD9 SievePointwise
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed.FirstD9Pairs (lifted lifted_sound)
open AdaptiveD9SharpFinePair (creditWord credit_word_sound)
open private bin_log from OppermannP2.D9PairBoxes
open private rangePairs_subset_ledger from OppermannP2.D9Ledger
open private volume_nonneg' from OppermannP2.FineD9Pairs

set_option Elab.async false
set_option exponentiation.threshold 10000

noncomputable section

private def tiles (k Z J Y : ℕ) (b : ℕ×ℕ) := localFineTiles (2*k+3945) 0 Z J Y 252 b

private def fiber (Z J Y : ℕ) (b : ℕ×ℕ) :=
  (ledgerPairs Z J Y).filter fun r => primePairBit r = b

abbrev RefundBound (Z J Y n A F : ℕ) :=
  (F:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*∑ m ∈ halfSupport n A (boundary Z),
    halfTent n A m * refund J Y m

def boxWord (k Z J Y : ℕ) (b : ℕ×ℕ) : ℕ :=
  ∑ i ∈ tiles k Z J Y b, creditWord (lifted k (pairCutoff i.1)) 0 Z J Y i.1 i.2

theorem box_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A k Z J Y : ℕ} (width : 2*k ≤ 3945) (zlo : 190 ≤ Z) (ypos : 0 < Y) (jy : Y ≤ J)
    (hn : 2^48 ≤ n) (height : 2^(1956+k) ≤ ((n+1)^2-1)^4) (b : ℕ×ℕ) :
    (boxWord k Z J Y b:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*∑ r ∈ fiber Z J Y b,
      SieveMass.pairRefundMass n A J Y r := by
  have np : 2 ≤ n := (by decide : 2 ≤ (2:ℕ)^48).trans hn
  have sub : (tiles k Z J Y b).biUnion (fun i => pairs i.1 i.2) ⊆ fiber Z J Y b := by
    intro r hr
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hr
    obtain ⟨prod, order, _, live⟩ := mem_filter.mp hi
    have lo := (mem_Ico.mp (mem_product.mp prod).1).1
    have cutP : pairs i.1 i.2 ⊆ ledgerPairs Z J Y :=
      rangePairs_subset_ledger (d:=1) (by omega) (le_max_left .. |>.trans lo) order live.le
    have located : pairTileBit i = b := by
      rw [tiles,localFineTiles_eq] at hi
      exact (mem_filter.mp hi).2
    obtain ⟨p,q⟩ := mem_product.mp (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨cutP hr,(Prod.ext (bin_log (by omega) p) (bin_log (by omega) q)).trans located⟩
  have priced : (boxWord k Z J Y b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ (tiles k Z J Y b).biUnion (fun i => pairs i.1 i.2), SieveMass.pairRefundMass n A J Y r := by
    unfold boxWord
    rw [Nat.cast_sum, sum_mul, sum_mul, sum_biUnion (pairedTiles_disjoint (tiles k Z J Y b)), mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨prod, order, live, _⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp (mem_product.mp prod).1
    have tlo : 191 ≤ pairCutoff i.1 := by unfold pairCutoff rangePairCutoff; omega
    have thi : pairCutoff i.1 ≤ 252 := by unfold pairCutoff rangePairCutoff; omega
    exact credit_word_sound theta root strong np (by omega) (le_max_left .. |>.trans lo)
      (by omega) (by omega) ypos jy live (lifted_sound theta root width hn height tlo thi)
  exact priced.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
    mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

private theorem sum_fibers (Z J Y : ℕ) (B : Finset (ℕ×ℕ)) (f : ℕ×ℕ → ℝ) :
    (∑ b ∈ B, ∑ r ∈ fiber Z J Y b, f r) =
      ∑ r ∈ (ledgerPairs Z J Y).filter (fun r => primePairBit r ∈ B), f r := by
  let P := (ledgerPairs Z J Y).filter (fun r => primePairBit r ∈ B)
  have h := sum_fiberwise_of_maps_to (s := P) (t := B) (g := primePairBit)
    (fun _ hr => (mem_filter.mp hr).2) f
  change _ = ∑ r ∈ P, f r
  rw [← h]
  apply sum_congr rfl
  intro b hb
  congr 1
  ext r
  simp only [P,fiber,mem_filter]
  exact ⟨fun ⟨hp,eq⟩ => ⟨⟨hp,eq.symm ▸ hb⟩,eq⟩, fun ⟨⟨hp,_⟩,eq⟩ => ⟨hp,eq⟩⟩

def refundWord (k Z J Y : ℕ) (boxes : Finset (ℕ×ℕ)) (analytic : ℕ×ℕ → ℕ) : ℕ :=
  ∑ b ∈ boxes, max (boxWord k Z J Y b) (analytic b)

theorem refund_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A k Z J Y : ℕ} (width : 2*k ≤ 3945) (zlo : 190 ≤ Z) (ypos : 0 < Y) (jy : Y ≤ J)
    (positive : 1 ≤ A) (hn : 2^48 ≤ n) (height : 2^(1956+k) ≤ ((n+1)^2-1)^4)
    (boxes : Finset (ℕ×ℕ)) (analytic : ℕ×ℕ → ℕ)
    (analysed : ∀ b ∈ boxes, (analytic b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs Z J Y with primePairBit r = b, SieveMass.pairRefundMass n A J Y r) :
    RefundBound Z J Y n A (refundWord k Z J Y boxes analytic) := by
  classical
  have h (b : ℕ×ℕ) (hb : b ∈ boxes) :
      ((max (boxWord k Z J Y b) (analytic b):ℕ):ℝ)*Y*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ fiber Z J Y b, SieveMass.pairRefundMass n A J Y r := by
    rw [Nat.cast_max, max_mul_of_nonneg _ _ (Nat.cast_nonneg _),
      max_mul_of_nonneg _ _ (volume_nonneg' n Z)]
    exact max_le (box_sound theta root strong width zlo ypos jy hn height b) (analysed b hb)
  have bound := sum_le_sum h
  rw [← mul_sum, sum_fibers, ← sum_mul, ← sum_mul, ← Nat.cast_sum] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply SieveMass.actual_refund positive (boundary Z) J Y _ (fun r => (r.1:ℝ)+1)
    (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2)))
  intro r hr
  obtain ⟨prod,order,lower⟩ := mem_filter.mp (mem_filter.mp hr).1
  obtain ⟨p,q⟩ := mem_product.mp prod
  exact ⟨(Nat.mem_primesBelow.mp p).2,(Nat.mem_primesBelow.mp q).2,order,lower,by linarith,le_rfl⟩

#print axioms box_sound
#print axioms refund_sound

end
end OppermannP2.AdaptiveD9VariablePhysical
