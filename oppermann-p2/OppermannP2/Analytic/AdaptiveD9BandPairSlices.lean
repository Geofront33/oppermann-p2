import OppermannP2.Analytic.AdaptiveD9BandCredit
import OppermannP2.Analytic.AdaptiveD9BandPairRoute

/-! The full-box slice and the two thin-slice families form a common
31-term index for the integer refund and the signed interpolation model. -/

namespace OppermannP2.AdaptiveD9CompactPairCredit

open Finset
open AdaptivePairHarmonic (cut)
open AdaptivePairSliceScore (slices)
open AdaptivePairWord (massWord)
open AdaptivePairRepriced (Choice profile)
open AdaptiveD9CompactPairBanks (bandPrice repriced price)
open AdaptivePairSpatialWord (PairChoice spatialWith spatialWith_bound)
open private certifiedPrice from OppermannP2.Analytic.AdaptiveD9BandCredit
open private baseWord leftWord rightWord from OppermannP2.Analytic.AdaptiveD9CompactPairCredit

set_option Elab.async false
set_option maxHeartbeats 0

abbrev RefundSlice := Option (Fin 15 ⊕ Fin 15)

def sliceCode : RefundSlice→ℕ
  | none => 0
  | some (.inl j) => j.val+1
  | some (.inr j) => j.val+16

def sliceMass (Z p q e : ℕ) : RefundSlice→ℕ
  | none => massWord (baseWord Z p q) e
  | some (.inl j) => massWord (leftWord Z p q 1 (j.val+1)) e
  | some (.inr j) => massWord (rightWord Z p q 1 (j.val+1)) e

def sliceWeight (J Y p q : ℕ) : RefundSlice→ℕ
  | none => J-Y-(cut p+cut q)
  | some _ => 1

def sliceDenominator : RefundSlice→ℕ
  | none => 1
  | some _ => 4

theorem sliceDenominator_pos (s : RefundSlice) : 0 < sliceDenominator s := by
  cases s <;> norm_num [sliceDenominator]

theorem refundWord_sum_slices (Z J Y p q e spatial : ℕ) :
    refundWord Z J Y p q 1 e spatial =
      ∑ i : RefundSlice, (sliceMass Z p q e i-spatial)*sliceWeight J Y p q i/(sliceDenominator i*Y) := by
  have expand (f : ℕ→ℕ) : (∑ j ∈ range 15, f (1+j))=(∑ j : Fin 15, f (j.val+1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1))]
    exact sum_congr rfl (fun j _ => by rw [Nat.add_comm 1 j])
  simp only [Fintype.sum_option,Fintype.sum_sum_type,refundWord,sliceMass,sliceWeight,sliceDenominator,
    slices,Nat.reduceDiv,Finset.sum_Ico_eq_sum_range,Nat.reduceSub,Nat.mul_one,Nat.one_mul,add_assoc]
  rw [expand (fun j => (massWord (leftWord Z p q 1 j) e-spatial)/(4*Y)),
    expand (fun j => (massWord (rightWord Z p q 1 j) e-spatial)/(4*Y))]

theorem refundWord_antitone {small large : ℕ} (h : small ≤ large) (Z J Y p q e : ℕ) :
    refundWord Z J Y p q 1 e large ≤ refundWord Z J Y p q 1 e small := by
  rw [refundWord_sum_slices,refundWord_sum_slices]
  exact sum_le_sum (fun i _ => Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h _)))

theorem bandPrice_eq_of_read {Z a J Y : ℕ} {choices : List Choice} {c : Choice} {b : ℕ×ℕ} {s : ℕ}
    (found : choices.find? (fun c => (c.p,c.q)==b)=some c)
    (gap : Y+cut c.p+cut c.q ≤ J)
    (value : AdaptiveD9VariablePairSpatial.spatialAt Z a c.p c.q c.level (fun k => (profile c k).2)=some s) :
    bandPrice Z a J Y choices b = refundWord Z J Y c.p c.q 1 c.error s := by
  have run : repriced Z a c=some { c with spatial := s } := by simp only [repriced,value,Option.map_some]
  unfold bandPrice certifiedPrice
  split
  · rename_i absent
    rw [found] at absent
    contradiction
  · rename_i d located
    have eq := Option.some.inj (located.symm.trans found)
    subst d
    rw [dite_eq_left gap]
    split
    · rename_i absent
      rw [run] at absent
      contradiction
    · rename_i d located
      have eq := Option.some.inj (located.symm.trans run)
      subst d
      rfl

theorem fixed_route_refund_le {Z a J Y : ℕ} {choices : List Choice} {c : Choice} {b : ℕ×ℕ} {s : ℕ}
    (found : choices.find? (fun c => (c.p,c.q)==b)=some c)
    (gap : Y+cut c.p+cut c.q ≤ J) (route : PairChoice)
    (value : spatialWith Z a c.p c.q c.level (fun k => (profile c k).2) route=some s) :
    refundWord Z J Y c.p c.q 1 c.error s ≤ bandPrice Z a J Y choices b := by
  obtain ⟨better,read,le⟩ := spatialWith_bound route value
  rw [bandPrice_eq_of_read found gap read]
  exact refundWord_antitone le Z J Y c.p c.q c.error

#print axioms refundWord_sum_slices
#print axioms fixed_route_refund_le

end OppermannP2.AdaptiveD9CompactPairCredit
