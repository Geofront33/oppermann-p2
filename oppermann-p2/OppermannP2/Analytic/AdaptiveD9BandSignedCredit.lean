import OppermannP2.Analytic.AdaptiveD9BandCredit
import OppermannP2.Analytic.AdaptiveD9BandPairExpression
import OppermannP2.Analytic.AdaptiveD9BandColumnModel

/-! A fixed set of signed pair slices yields a concave credit after the
trim normalization is cleared. Signed integer floors also work at an
endpoint where a selected slice has negative net mass. -/

namespace OppermannP2.BrunBudget

open Finset Real
open AdaptivePairSpatialWord (PairExpression)
open AdaptiveD9CompactPairBanks (signed_refund_le)
open private sum_convex from OppermannP2.Analytic.AdaptiveD9BandColumnModel

set_option Elab.async false
set_option maxHeartbeats 0

private theorem signed_floor_lower (m : ℤ) {d Y : ℕ} (dp : 0 < d) (yp : 0 < Y) :
    (((m/((d:ℤ)*Y):ℤ):ℝ)*(Y:ℝ)) ≤ (m:ℝ)/d := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  apply (le_div_iff₀ pos).mpr
  have positive : (0:ℤ) < (d:ℤ)*Y := by positivity
  have lower := Int.ediv_mul_le m positive.ne'
  have cast : (((m/((d:ℤ)*Y):ℤ):ℝ)*((d:ℝ)*Y)) ≤ m := by exact_mod_cast lower
  rw [mul_right_comm,mul_assoc]
  exact cast

def signedPairWord {ι : Type*} (selected : Finset ι) (mass weight denominator : ι→ℕ)
    (spatial Y : ℕ) : ℤ :=
  ∑ i∈selected, (((mass i:ℤ)-spatial)*weight i)/((denominator i:ℤ)*Y)

noncomputable def signedPairModel {ι : Type*} (selected : Finset ι) (mass : ι→ℕ)
    (weight : ι→ℝ) (denominator : ι→ℕ) (spatial : ℝ) : ℝ :=
  ∑ i∈selected, ((mass i:ℝ)-spatial)*weight i/denominator i

theorem signedPairWord_le_model {ι : Type*} (selected : Finset ι) (mass weight denominator : ι→ℕ)
    {spatial Y : ℕ} {model : ℝ} (lower : model ≤ spatial) (yp : 0 < Y)
    (dp : ∀ i∈selected, 0 < denominator i) :
    (Y:ℝ)*(signedPairWord selected mass weight denominator spatial Y:ℝ) ≤
      signedPairModel selected mass (fun i => weight i) denominator model := by
  simp only [signedPairWord,signedPairModel,Int.cast_sum,mul_sum]
  apply sum_le_sum
  intro i use
  rw [mul_comm (Y:ℝ)]
  have h := signed_floor_lower (((mass i:ℤ)-spatial)*weight i) (dp i use) yp
  push_cast at h
  refine h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left lower _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem signedPairModel_le_clipped {ι : Type*} {selected all : Finset ι} (included : selected ⊆ all)
    (mass weight denominator : ι→ℕ) {spatial Y : ℕ} {model error : ℝ}
    (upper : (spatial:ℝ) ≤ model+error) (yp : 0 < Y) (dp : ∀ i∈selected, 0<denominator i) :
    signedPairModel selected mass (fun i => weight i) denominator model ≤
      (Y:ℝ)*(∑ i∈all, (((mass i-spatial)*weight i/(denominator i*Y):ℕ):ℝ))+
        ((selected.card:ℝ)*Y+error*(∑ i∈selected, (weight i:ℝ)/denominator i)) := by
  have shifted := signed_refund_le included mass weight denominator spatial Y yp dp
  have move : signedPairModel selected mass (fun i => weight i) denominator model ≤
      (∑ i∈selected, ((mass i:ℝ)-spatial)*weight i/denominator i)+
        error*(∑ i∈selected, (weight i:ℝ)/denominator i) := by
    simp only [signedPairModel,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←mul_div_assoc,←add_div,←add_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith only [upper]) (Nat.cast_nonneg _)
  linarith only [move,shifted]

theorem signedPairModel_concave {ι : Type*} (selected : Finset ι) (mass denominator : ι→ℕ)
    (w s : ι→ℝ) (expr : PairExpression) (anchor : ℕ)
    (fit : ∀ i ∈ selected, 0 ≤ w i ∧ 0 ≤ s i ∧ 2 * s i ≤ (3 * log 2 / 32) * w i) :
    ConcaveOn ℝ (Set.Ici 0) (fun h =>
      signedPairModel selected mass (fun i => w i+s i*h) denominator (expr.model anchor h)) := by
  let fee := fun i h => ((w i+s i*h)*expr.model anchor h)/(denominator i:ℝ)
  let gain := fun i h => (mass i:ℝ)*(w i+s i*h)/(denominator i:ℝ)
  have convexFee : ConvexOn ℝ (Set.Ici 0) (fun h => ∑ i∈selected, fee i h) := by
    apply sum_convex
    intro i used
    obtain ⟨wp,sp,room⟩ := fit i used
    have scale : 0≤(1:ℝ)/(denominator i:ℝ) := by positivity
    apply ((expr.convex anchor wp sp room).smul scale).congr
    intro _ _
    simp only [fee,smul_eq_mul,div_eq_mul_inv]
    ring
  have affineGain : ConcaveOn ℝ (Set.Ici 0) (fun h => ∑ i∈selected, gain i h) := by
    refine ⟨convex_Ici (0:ℝ),?_⟩
    intro a _ b _ x y _ _ total
    simp only [smul_eq_mul,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    change x*gain i a+y*gain i b ≤ gain i (x*a+y*b)
    unfold gain
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linear_combination ((mass i:ℝ)*w i)*total
  apply (affineGain.sub convexFee).congr
  intro _ _
  simp only [Pi.sub_apply,←sum_sub_distrib,signedPairModel]
  apply sum_congr rfl
  intro i _
  unfold gain fee
  ring

#print axioms signedPairWord_le_model
#print axioms signedPairModel_le_clipped
#print axioms signedPairModel_concave

end OppermannP2.BrunBudget
