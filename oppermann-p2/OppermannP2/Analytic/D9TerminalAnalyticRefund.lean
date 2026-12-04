import OppermannP2.D9Ledger

/-! Sum disjoint analytic refund boxes and reuse a refund at a larger score gap. -/

namespace OppermannP2.D9Terminal

open Finset LegendreP2 SievePointwise
open FineD9 (ledgerPairs primePairBit)
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

theorem analyticRefund_of_boxes {n A Z J Y F : ℕ} (positive : 1 ≤ A)
    (keys : Finset (ℕ × ℕ)) (credit : ℕ × ℕ → ℕ)
    (sound : ∀ b ∈ keys, (credit b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs Z J Y with primePairBit r=b,
        SieveMass.pairRefundMass n A J Y r)
    (quoted : F ≤ ∑ b ∈ keys, credit b) :
    (F:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ m ∈ halfSupport n A (boundary Z), halfTent n A m*refund (J:ℝ) Y m := by
  classical
  let pairs := (ledgerPairs Z J Y).filter (fun r => primePairBit r ∈ keys)
  have inside (r : ℕ × ℕ) (hr : r ∈ pairs) : primePairBit r ∈ keys := (mem_filter.mp hr).2
  have good (r : ℕ × ℕ) (hr : r ∈ pairs) :
      r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ boundary Z ≤ (r.1:ℝ) := by
    have h := (mem_filter.mp hr).1
    unfold ledgerPairs at h
    obtain ⟨prod, less, lower⟩ := mem_filter.mp h
    obtain ⟨p,q⟩ := mem_product.mp prod
    exact ⟨(Nat.mem_primesBelow.mp p).2, (Nat.mem_primesBelow.mp q).2, less, lower⟩
  have cell (b : ℕ × ℕ) (hb : b∈keys) :
      pairs.filter (fun r => primePairBit r=b) = (ledgerPairs Z J Y).filter (fun r => primePairBit r=b) := by
    ext r
    simp only [pairs, mem_filter, and_assoc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,h.2.symm ▸ hb,h.2⟩
  have summed := sum_le_sum (s:=keys) sound
  simp only [←sum_mul, ←mul_sum, ←Nat.cast_sum] at summed
  have fibers :
      (∑ b ∈ keys, ∑ r ∈ ledgerPairs Z J Y with primePairBit r=b, SieveMass.pairRefundMass n A J Y r) =
        ∑ r ∈ pairs, SieveMass.pairRefundMass n A J Y r := by
    rw [←Finset.sum_fiberwise_of_maps_to inside]
    exact sum_congr rfl (fun b hb => congrArg (fun s : Finset (ℕ × ℕ) => s.sum _) (cell b hb).symm)
  have actual := SieveMass.actual_refund (n:=n) positive (boundary Z) J Y pairs (fun r => (r.1:ℝ)+1)
    (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2))) (fun r hr => by
      obtain ⟨primeP,primeQ,less,lower⟩ := good r hr
      exact ⟨primeP,primeQ,less,lower,by linarith,le_rfl⟩)
  change (∑ r ∈ pairs, SieveMass.pairRefundMass n A J Y r) ≤ _ at actual
  rw [fibers] at summed
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr quoted)
    (Nat.cast_nonneg Y)) (HalfTable.halfTableVolume_nonneg n Z)).trans
      (summed.trans (mul_le_mul_of_nonneg_left actual (Nat.cast_nonneg _)))

theorem analyticRefund_reuse {n A Z J₀ Y₀ J Y F : ℕ}
    (gap : (J₀:ℝ)-Y₀ ≤ (J:ℝ)-Y)
    (prior : (F:ℝ)*Y₀*halfTableVolume n Z ≤
      (scale:ℝ)*∑ m ∈ halfSupport n A (boundary Z), halfTent n A m*refund (J₀:ℝ) Y₀ m) :
    ((F*Y₀/Y:ℕ):ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ m ∈ halfSupport n A (boundary Z), halfTent n A m*refund (J:ℝ) Y m := by
  have directed : ((F*Y₀/Y:ℕ):ℝ)*Y ≤ (F:ℝ)*Y₀ := by
    exact_mod_cast Nat.div_mul_le_self (F*Y₀) Y
  have more (m : ℕ) : refund J₀ Y₀ m ≤ refund J Y m := by
    unfold refund
    generalize m.primeFactorsList.dedup = ps
    cases ps with
    | nil => exact le_rfl
    | cons p qs =>
      induction qs with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (max_le_max le_rfl (by linarith only [gap])) ih
  refine ((mul_le_mul_of_nonneg_right directed (HalfTable.halfTableVolume_nonneg n Z)).trans prior).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (more m) (show 0 ≤ halfTent n A m from le_max_left ..))
    (Nat.cast_nonneg _)

#print axioms analyticRefund_of_boxes
#print axioms analyticRefund_reuse

end OppermannP2.D9Terminal
