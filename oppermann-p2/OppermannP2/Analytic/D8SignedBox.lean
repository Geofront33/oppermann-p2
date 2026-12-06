import OppermannP2.Analytic.AdaptiveD9VariablePairRefund

/-! Signed D8 mass for a full box and its thirty side slices, with
one real spatial upper bound and no individual refund words. -/

namespace OppermannP2.D8SignedBox

open Finset LegendreP2
open LegendreP2.DyadicPrimeMass (boundary)
open LegendreP2.BlockSieve (V)
open HalfTable (halfTableVolume quarterPrefix)
open AdaptiveD9VariablePairScore
open AdaptivePairHarmonic (cut)
open AdaptivePairSliceMass (cofactor)
open AdaptivePairSliceScore (slices)
open private volume_nonneg' from OppermannP2.FineD9Pairs
open private orderedPairs_injective from OppermannP2.Analytic.AdaptiveWindow
open private cofactorMass_le_of_survives from OppermannP2.SieveMass
open private old_box in_ledger from OppermannP2.Analytic.AdaptiveD9VariablePairRefund
open private score_bound from OppermannP2.Analytic.AdaptiveD9VariablePairScore

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 800000

/-- The harmonic volume ratio used for the common D8 mass. -/
def volumeRatio (Z v : ℕ) : ℝ := (Z:ℝ)/v*(27^4/(27^4+11))

private theorem harmonic_real (vol_ratio : FineD9.QuarterVolumeRatio)
    {n Z v : ℕ} (zlo : 190 ≤ Z) (level : Z ≤ v) {P Q : Finset ℕ}
    (ordered : ∀ r ∈ P ×ˢ Q, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    {l r : ℝ} (ln : 0 ≤ l) (rn : 0 ≤ r)
    (left : l ≤ ∑ p ∈ P, (p:ℝ)⁻¹) (right : r ≤ ∑ q ∈ Q, (q:ℝ)⁻¹) :
    l*r*volumeRatio Z v * halfTableVolume n Z ≤
      (halfRadius n:ℝ)*(∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹)*
        V (quarterPrefix v) := by
  let R := ∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹
  have compare : l*r ≤ R := by
    unfold R
    rw [sum_image (orderedPairs_injective ordered)]
    have flip (a : ℕ×ℕ) : (((a.1*a.2:ℕ):ℝ))⁻¹ = (a.1:ℝ)⁻¹*(a.2:ℝ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv_rev, mul_comm]
    simp_rw [flip]
    rw [sum_product]
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_le_mul left right rn (sum_nonneg fun _ _ => by positivity)
  calc
    _ = (l*r)*(volumeRatio Z v*halfTableVolume n Z) := mul_assoc ..
    _ ≤ (l*r)*halfTableVolume n v :=
      mul_le_mul_of_nonneg_left (FineD9.relVolume_of_ratio vol_ratio (n := n)
        (by omega : 160 ≤ Z) level) (mul_nonneg ln rn)
    _ ≤ R*halfTableVolume n v := mul_le_mul_of_nonneg_right compare (volume_nonneg' n v)
    _ = _ := by unfold halfTableVolume; ring

/-- The signed, unrounded mass is a lower bound even if the available
mass is negative. Its spatial bound can come from a common moment. -/
theorem available_real {n A Z v level : ℕ} (R : Finset (ℕ×ℕ))
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (ordered : ∀ r ∈ R, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    (past : ∀ r ∈ R, (r.1:ℝ) < boundary v)
    (brackets : AdaptiveSupport.Brackets (quarterPrefix v) rows)
    {h e s : ℝ}
    (relative : AdaptiveBracket.direction false *
      (AdaptiveSupport.harmonic (rows false level) - V (quarterPrefix v)) ≤ V (quarterPrefix v)*e)
    (eFit : e ≤ 1)
    (harmonic : h*halfTableVolume n Z ≤
      (halfRadius n:ℝ)*(∑ d ∈ R.image (fun r => (r.1*r.2:ℕ)),(d:ℝ)⁻¹)*V (quarterPrefix v))
    (spatial : |halfTentRectangle n A (R.image (fun r => (r.1*r.2:ℕ)))
      (AdaptiveWindow.moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
      s * halfTableVolume n Z) :
    (h*(1-e)-s)*halfTableVolume n Z ≤ ∑ r ∈ R, cofactor n A r := by
  let D := R.image (fun r => (r.1*r.2:ℕ))
  let B := (halfRadius n:ℝ)*(∑ d ∈ D,(d:ℝ)⁻¹)*V (quarterPrefix v)
  let E := |halfTentRectangle n A D (AdaptiveWindow.moduli (rows false level))
    (fun _ => 1) AdaptiveWindow.sign|
  have upper := AdaptiveWindow.weighted_cofactor_error (z := boundary v) (e := e)
    n A level false D (fun _ => (1:ℝ)) (fun _ _ => zero_le_one) brackets relative
  dsimp only at upper
  simp only [AdaptiveBracket.direction, Bool.false_eq_true, ite_false,
    neg_one_mul, one_mul, one_div] at upper
  change -((∑ d ∈ D, SieveMass.cofactorMass n A d (boundary v))-B) ≤ B*e+E at upper
  have compare : (∑ d ∈ D, SieveMass.cofactorMass n A d (boundary v)) ≤
      ∑ r ∈ R, cofactor n A r := by
    rw [show D = R.image (fun r => r.1*r.2) by rfl, sum_image (orderedPairs_injective ordered)]
    apply sum_le_sum
    intro r hr
    apply cofactorMass_le_of_survives
    intro m _ hm
    refine ⟨hm.1, fun p hp hd => ?_⟩
    have here : r.1 < p := by exact_mod_cast (past r hr).trans_le (hm.2 p hp hd)
    exact_mod_cast Nat.succ_le_of_lt here
  have harmonic' : h*halfTableVolume n Z ≤ B := harmonic
  have spatial' : E ≤ s*halfTableVolume n Z := spatial
  have hh := mul_le_mul_of_nonneg_right harmonic' (sub_nonneg.mpr eFit)
  linarith only [upper, compare, hh, spatial',
    show (h*(1-e)-s)*halfTableVolume n Z =
      (h*halfTableVolume n Z)*(1-e)-s*halfTableVolume n Z by ring,
    show B*(1-e) = B-B*e by ring]

/-- One bulk charge and the two reciprocal first moments. -/
def harmonicMoment (gain l r leftTotal rightTotal : ℝ) : ℝ :=
  gain*l*r+(leftTotal*r+l*rightTotal)/4

/-- The same discrepancy is charged to the full box and all thirty slices. -/
def signedPrice (gain l r leftTotal rightTotal ratio e spatial : ℝ) : ℝ :=
  harmonicMoment gain l r leftTotal rightTotal * ratio * (1-e) -
    (gain+15/2)*spatial

private theorem moment_identity (gain l r ratio e spatial : ℝ) (L R : ℕ → ℝ) :
    signedPrice gain l r (∑ j ∈ slices 1,L j) (∑ j ∈ slices 1,R j) ratio e spatial =
      gain*(l*r*ratio*(1-e)-spatial) +
        (∑ j ∈ slices 1,(L j*r*ratio*(1-e)-spatial)/4) +
        (∑ j ∈ slices 1,(l*R j*ratio*(1-e)-spatial)/4) := by
  have count : (slices 1).card = 15 := by decide
  symm
  simp only [div_eq_mul_inv, sub_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
    count, Nat.cast_ofNat, ← sum_mul, ← mul_sum, signedPrice, harmonicMoment]
  ring

/-- An unrounded analytic box lower bound, in units of the actual half
volume. The reciprocal numerators and discrepancies can now be grouped
before endpoint rounding. No generated choices are imported here. -/
theorem signed_box (vol_ratio : FineD9.QuarterVolumeRatio)
    {n A Z J Y p q level : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p)
    (pmin : 47 ≤ p) (pq : p < q) (gap : Y+cut p+cut q ≤ J)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix (cut p)) rows)
    {e spatial l r : ℝ} (eFit : e ≤ 1) (ln : 0 ≤ l) (rn : 0 ≤ r)
    (relative : AdaptiveBracket.direction false *
      (AdaptiveSupport.harmonic (rows false level) - V (quarterPrefix (cut p))) ≤
      V (quarterPrefix (cut p))*e)
    (left : l ≤ ∑ p' ∈ fullLeft Z p, (p':ℝ)⁻¹)
    (right : r ≤ ∑ q' ∈ fullRight q, (q':ℝ)⁻¹)
    (L R : ℕ → ℝ)
    (sideLeft : ∀ j ∈ slices 1, 0 ≤ L j ∧ L j ≤
      ∑ p' ∈ FinePrimeMass.block (leftLo Z p) (AdaptivePairSliceScore.endpoint (leftLo Z p) p 1 j),
        (p':ℝ)⁻¹)
    (sideRight : ∀ j ∈ slices 1, 0 ≤ R j ∧ R j ≤
      ∑ q' ∈ FinePrimeMass.block (AdaptivePairSliceScore.rightLo q)
        (AdaptivePairSliceScore.endpoint (AdaptivePairSliceScore.rightLo q) q 1 j), (q':ℝ)⁻¹)
    (rectangle : ∀ P Q : Finset ℕ, P ×ˢ Q ⊆ box Z p q →
      |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
          (AdaptiveWindow.moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
        spatial*halfTableVolume n Z) :
    signedPrice (J-Y-(cut p+cut q):ℕ) l r (∑ j ∈ slices 1,L j) (∑ j ∈ slices 1,R j)
        (volumeRatio Z (cut p)) e spatial * halfTableVolume n Z ≤
      ∑ r ∈ FineD9.ledgerPairs Z J Y with FineD9.primePairBit r=(p,q),
        SieveMass.pairRefundMass n A J Y r := by
  let V₀ := halfTableVolume n Z
  let ratio := volumeRatio Z (cut p)
  let g := J-Y-(cut p+cut q)
  have available {P Q : Finset ℕ} {u w : ℝ}
      (within : P ×ˢ Q ⊆ box Z p q) (un : 0 ≤ u) (wn : 0 ≤ w)
      (leftMass : u ≤ ∑ p' ∈ P,(p':ℝ)⁻¹) (rightMass : w ≤ ∑ q' ∈ Q,(q':ℝ)⁻¹) :
      (u*w*ratio*(1-e)-spatial)*V₀ ≤ ∑ a ∈ P ×ˢ Q, cofactor n A a := by
    have order a ha := AdaptivePairHarmonic.ordered pmin pq a (old_box zlo zfit (within ha))
    exact available_real _ order
      (fun a ha => AdaptivePairHarmonic.before_cut pmin a (old_box zlo zfit (within ha)))
      brackets relative eFit (harmonic_real vol_ratio zlo zfit order un wn leftMass rightMass)
      (rectangle P Q within)
  have bulk : (l*r*ratio*(1-e)-spatial)*V₀ ≤ ∑ a ∈ box Z p q, cofactor n A a :=
    available Subset.rfl ln rn left right
  have sideL (j : ℕ) (hj : j ∈ slices 1) :
      (L j*r*ratio*(1-e)-spatial)*V₀ ≤ ∑ a ∈ leftSlice Z p q 1 j, cofactor n A a :=
    available (left_subset zlo zfit hj) (sideLeft j hj).1 rn (sideLeft j hj).2 right
  have sideR (j : ℕ) (hj : j ∈ slices 1) :
      (l*R j*ratio*(1-e)-spatial)*V₀ ≤ ∑ a ∈ rightSlice Z p q 1 j, cofactor n A a :=
    available (right_subset (pmin.trans pq.le) hj) ln (sideRight j hj).1 left (sideRight j hj).2
  have onL : (∑ j ∈ slices 1,(L j*r*ratio*(1-e)-spatial)/4)*V₀ ≤
      ∑ j ∈ slices 1,(1:ℝ)/4*(∑ a ∈ leftSlice Z p q 1 j, cofactor n A a) := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    linarith only [sideL j hj, show (L j*r*ratio*(1-e)-spatial)/4*V₀ =
      ((L j*r*ratio*(1-e)-spatial)*V₀)/4 by ring]
  have onR : (∑ j ∈ slices 1,(l*R j*ratio*(1-e)-spatial)/4)*V₀ ≤
      ∑ j ∈ slices 1,(1:ℝ)/4*(∑ a ∈ rightSlice Z p q 1 j, cofactor n A a) := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    linarith only [sideR j hj, show (l*R j*ratio*(1-e)-spatial)/4*V₀ =
      ((l*R j*ratio*(1-e)-spatial)*V₀)/4 by ring]
  have onBulk := mul_le_mul_of_nonneg_left bulk (Nat.cast_nonneg g : 0 ≤ (g:ℝ))
  change signedPrice g l r (∑ j ∈ slices 1,L j) (∑ j ∈ slices 1,R j) ratio e spatial * V₀ ≤ _
  rw [moment_identity, add_mul, add_mul, mul_assoc]
  apply (add_le_add (add_le_add onBulk onL) onR).trans
  refine (by simpa only [Nat.cast_one] using score_bound (n:=n) (A:=A) (step:=1) zlo zfit pmin pq gap : _ ≤ _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (in_ledger zlo zfit pmin pq gap)
    (fun a _ _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))

#print axioms signed_box

end
end OppermannP2.D8SignedBox
