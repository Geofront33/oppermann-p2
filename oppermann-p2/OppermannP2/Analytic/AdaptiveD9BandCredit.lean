import OppermannP2.Analytic.AdaptiveD9Band
import OppermannP2.Analytic.AdaptiveD9BandPhysical

/-! Transfer a locally repriced pair from a shared checked profile. -/

namespace OppermannP2.AdaptiveD9CompactPairBanks

open Finset LegendreP2
open HalfTable (scale halfTableVolume)
open FineD9 (ledgerPairs primePairBit)
open AdaptivePairRepriced (Choice)
open AdaptivePairError (cut)

set_option Elab.async false

def PriceReceipt (Z a J Y : ℕ) (choices : List Choice) (b : ℕ×ℕ) (w : ℕ) : Prop :=
  w=0 ∨ ∃ c ∈ choices, ∃ d, Y+cut c.p+cut c.q ≤ J ∧ repriced Z a c=some d ∧
    b=(d.p,d.q) ∧ w=price Z J Y d

private theorem repriced_location {Z a : ℕ} {c d : Choice} (h : repriced Z a c=some d) :
    (d.p,d.q)=(c.p,c.q) := by
  unfold repriced at h
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

private def certifiedPrice (Z a J Y : ℕ) (choices : List Choice) (b : ℕ×ℕ) :
    {w : ℕ // PriceReceipt Z a J Y choices b w} :=
  match found : choices.find? (fun c => (c.p,c.q)==b) with
  | none => ⟨0,Or.inl rfl⟩
  | some c =>
    if gap : Y+cut c.p+cut c.q ≤ J then
      match run : repriced Z a c with
      | none => ⟨0,Or.inl rfl⟩
      | some d =>
        have hit := List.find?_some found
        have loc : (c.p,c.q)=b := beq_iff_eq.mp hit
        ⟨price Z J Y d, Or.inr ⟨c,List.mem_of_find?_eq_some found,d,gap,run,
          ((repriced_location run).trans loc).symm,rfl⟩⟩
    else ⟨0,Or.inl rfl⟩

def bandPrice (Z a J Y : ℕ) (choices : List Choice) (b : ℕ×ℕ) : ℕ :=
  (certifiedPrice Z a J Y choices b).val

theorem bandPrice_receipt (Z a J Y : ℕ) (choices : List Choice) (b : ℕ×ℕ) :
    PriceReceipt Z a J Y choices b (bandPrice Z a J Y choices b) :=
  (certifiedPrice Z a J Y choices b).property

theorem priceReceipt_sound (bank : Banks) {n A a Z J Y : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4) (zlo : 190 ≤ Z)
    (choices : List Choice) (checked : ∀ c ∈ choices, ProfileChecked bank Z c) {b : ℕ×ℕ} {w : ℕ}
    (receipt : PriceReceipt Z a J Y choices b w) :
    (w:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs Z J Y with primePairBit r=b, SieveMass.pairRefundMass n A J Y r := by
  rcases receipt with zero | ⟨c, listed, d, gap, chosen, located, amount⟩
  · rw [zero, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))
  · subst b
    subst w
    exact sound bank hn hA height zlo d (ProfileChecked.reprice (checked c listed) gap chosen)

/-- Keep a fixed set of slices and use the signed net mass when interpolating
across a height band. Even a slice that is inactive at an earlier height
contributes a legitimate lower bound, because the actual ledger clips it at
zero. The only normalization loss is one floor unit per chosen slice. -/
theorem signed_refund_le {ι : Type*} {s t : Finset ι} (included : s ⊆ t)
    (mass weight denominator : ι → ℕ) (spatial Y : ℕ) (yp : 0 < Y)
    (positive : ∀ i∈s, 0 < denominator i) :
    (∑ i∈s, ((mass i:ℝ)-spatial)*weight i/denominator i) ≤
      (Y:ℝ)*(∑ i∈t, (((mass i-spatial)*weight i/(denominator i*Y):ℕ):ℝ))+(s.card:ℝ)*Y := by
  have bill (i : ι) : 0 ≤ (((mass i-spatial)*weight i/(denominator i*Y):ℕ):ℝ) := Nat.cast_nonneg _
  have cost : (s.card:ℝ)*Y = ∑ _ ∈ s, (Y:ℝ) := by simp
  calc
    _ ≤ (Y:ℝ)*(∑ i∈s, (((mass i-spatial)*weight i/(denominator i*Y):ℕ):ℝ))+(s.card:ℝ)*Y := by
      rw [mul_sum,cost,←sum_add_distrib]
      apply sum_le_sum
      intro i used
      have dpos : 0 < (denominator i:ℝ) := by exact_mod_cast positive i used
      have amount : (mass i:ℝ)-spatial ≤ (mass i-spatial:ℕ) := by
        rcases le_total spatial (mass i) with good | bad
        · rw [Nat.cast_sub good]
        · rw [Nat.sub_eq_zero_of_le bad,Nat.cast_zero]
          exact sub_nonpos.mpr (by exact_mod_cast bad)
      have shift := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right amount (Nat.cast_nonneg (weight i))) dpos.le
      refine shift.trans ?_
      simpa only [Nat.cast_mul] using AdaptiveD9BandPhysical.floor_cleared (N:=(mass i-spatial)*weight i)
        (D:=denominator i) (Y:=Y) (positive i used) yp
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg included (fun i _ _ => bill i)) (Nat.cast_nonneg Y)) _

#print axioms priceReceipt_sound
#print axioms bandPrice_receipt
#print axioms signed_refund_le

end OppermannP2.AdaptiveD9CompactPairBanks
