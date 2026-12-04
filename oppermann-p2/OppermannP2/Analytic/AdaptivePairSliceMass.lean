import OppermannP2.Analytic.AdaptiveD9SharpFinePair

/-! Fixed-point lower bounds on the unweighted cofactor mass of product-axis
rectangles. This allows several score increments to reuse each common row. -/

namespace OppermannP2.AdaptivePairSliceMass

open Finset Real LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9SharpFinePair (fineMassWord)
open HalfTable (scale quarterPrefix halfTableVolume)
open BlockSieve (V)
open AdaptiveWords (profileValue)
open AdaptivePairWord (massWord massWord_sound)
open private relVolume volume_nonneg' from OppermannP2.FineD9Pairs
open private orderedPairs_injective from OppermannP2.Analytic.AdaptiveWindow
open private cofactorMass_le_of_survives from OppermannP2.SieveMass

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192

def fineMass (lo hi : ℕ) : ℕ := ∑ i ∈ Ico lo hi, fineMassWord i

def harmonicWord (v m l : ℕ) : ℕ :=
  m*l*190*27^4/(scale*v*(27^4+11))

def cofactor (n A : ℕ) (r : ℕ×ℕ) : ℝ :=
  SieveMass.cofactorMass n A (r.1*r.2) ((r.1:ℝ)+1)

theorem cofactor_nonneg (n A : ℕ) (r : ℕ×ℕ) : 0 ≤ cofactor n A r :=
  SieveMass.cofactorMass_nonneg ..

private theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

private theorem value_eq (w : ℕ) : profileValue w = (w:ℝ)/scale := by
  norm_num [profileValue,scale]

theorem fineMass_sound (root : ThetaRoot) (strong : StrongTheta) {lo hi : ℕ}
    (minLo : 760 ≤ lo) (order : lo ≤ hi) :
    (fineMass lo hi:ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block lo hi, (p:ℝ)⁻¹ := by
  rw [FineD9.sum_over_bins lo hi order, fineMass, Nat.cast_sum, sum_div]
  exact sum_le_sum fun j hj => AdaptiveD9SharpFinePair.mass_sound root strong
    (minLo.trans (mem_Ico.mp hj).1)

private theorem floor_word {v m l : ℕ} (hv : 0 < v) :
    profileValue (harmonicWord v m l) ≤
      ((m:ℝ)/scale)*((l:ℝ)/scale)*((190:ℝ)/v*(27^4/(27^4+11))) := by
  let d : ℕ := scale*v*(27^4+11)
  let k : ℕ := m*l*190*27^4
  have vpos : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  have dpos : 0 < (d:ℝ) := by
    dsimp only [d]
    push_cast
    exact mul_pos (mul_pos scale_pos vpos) (by norm_num)
  have floor : (harmonicWord v m l:ℝ) ≤ (k:ℝ)/d := (le_div_iff₀ dpos).mpr (by
    exact_mod_cast (show harmonicWord v m l*d ≤ k from Nat.div_mul_le_self k d))
  rw [value_eq]
  refine (div_le_div_of_nonneg_right floor scale_pos.le).trans_eq ?_
  dsimp only [k,d]
  push_cast
  field_simp [scale_pos.ne', vpos.ne']
  ring

theorem harmonic_sound (theta : Theta4) (root : ThetaRoot) {n v m l : ℕ}
    (hv : 190 ≤ v) {P Q : Finset ℕ}
    (ordered : ∀ r ∈ P ×ˢ Q, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    (left : (m:ℝ)/scale ≤ ∑ p ∈ P, (p:ℝ)⁻¹)
    (right : (l:ℝ)/scale ≤ ∑ q ∈ Q, (q:ℝ)⁻¹) :
    profileValue (harmonicWord v m l)*halfTableVolume n 190 ≤
      (halfRadius n:ℝ)*(∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹)*
        V (quarterPrefix v) := by
  let C := ((m:ℝ)/scale)*((l:ℝ)/scale)
  let ratio := (190:ℝ)/v*(27^4/(27^4+11))
  let R := ∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹
  have compare : C ≤ R := by
    unfold C R
    rw [sum_image (orderedPairs_injective ordered)]
    have flip (r : ℕ×ℕ) : (((r.1*r.2:ℕ):ℝ))⁻¹ = (r.1:ℝ)⁻¹*(r.2:ℝ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv_rev, mul_comm]
    simp_rw [flip]
    rw [sum_product]
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_le_mul left right (by positivity) (sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ (C*ratio)*halfTableVolume n 190 :=
      mul_le_mul_of_nonneg_right (floor_word (by omega)) (volume_nonneg' n 190)
    _ = C*(ratio*halfTableVolume n 190) := mul_assoc ..
    _ ≤ C*halfTableVolume n v := mul_le_mul_of_nonneg_left
      (relVolume theta root (n := n) (by decide : 160 ≤ 190) hv) (by dsimp [C]; positivity)
    _ ≤ R*halfTableVolume n v := mul_le_mul_of_nonneg_right compare (volume_nonneg' n v)
    _ = _ := by unfold halfTableVolume; ring

/-- The harmonic and rectangle errors are charged once to this particular
mass. The positive part is justified by the nonnegative actual cofactor sum. -/
theorem available_sound {n A v level h e s : ℕ} (R : Finset (ℕ×ℕ))
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (ordered : ∀ r ∈ R, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    (past : ∀ r ∈ R, (r.1:ℝ) < boundary v)
    (brackets : AdaptiveSupport.Brackets (quarterPrefix v) rows)
    (relative : AdaptiveBracket.direction false *
      (AdaptiveSupport.harmonic (rows false level) - V (quarterPrefix v)) ≤
      V (quarterPrefix v)*profileValue e) (eFit : e ≤ scale)
    (harmonic : profileValue h*halfTableVolume n 190 ≤
      (halfRadius n:ℝ)*(∑ d ∈ R.image (fun r => (r.1*r.2:ℕ)),(d:ℝ)⁻¹)*V (quarterPrefix v))
    (spatial : |halfTentRectangle n A (R.image (fun r => (r.1*r.2:ℕ)))
      (AdaptiveWindow.moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
      profileValue s * halfTableVolume n 190) :
    ((massWord h e-s:ℕ):ℝ)*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ R, cofactor n A r := by
  let D := R.image (fun r => (r.1*r.2:ℕ))
  let U := halfTableVolume n 190
  let B := (halfRadius n:ℝ)*(∑ d ∈ D,(d:ℝ)⁻¹)*V (quarterPrefix v)
  let E := |halfTentRectangle n A D (AdaptiveWindow.moduli (rows false level))
    (fun _ => 1) AdaptiveWindow.sign|
  have up := AdaptiveWindow.weighted_cofactor_error (z := boundary v) (e := profileValue e)
    n A level false D (fun _ => (1:ℝ)) (fun _ _ => zero_le_one) brackets relative
  dsimp only at up
  simp only [AdaptiveBracket.direction, Bool.false_eq_true, ite_false,
    neg_one_mul, one_mul, one_div] at up
  change -((∑ d ∈ D, SieveMass.cofactorMass n A d (boundary v))-B) ≤ B*profileValue e+E at up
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
  have lo : B*(1-profileValue e)-E ≤ ∑ r ∈ R, cofactor n A r :=
    by linarith only [up,compare]
  by_cases fits : s ≤ massWord h e
  · have hp : 0 ≤ 1-profileValue e := by
      rw [value_eq]
      exact sub_nonneg.mpr ((div_le_one scale_pos).mpr (Nat.cast_le.mpr eFit))
    have minBound : (profileValue (massWord h e)-profileValue s)*U ≤
        ∑ r ∈ R, cofactor n A r := by
      calc
        _ = profileValue (massWord h e)*U-profileValue s*U := sub_mul ..
        _ ≤ (profileValue h*U)*(1-profileValue e)-E := by
          apply sub_le_sub _ spatial
          calc
            _ ≤ (profileValue h*(1-profileValue e))*U :=
              mul_le_mul_of_nonneg_right (massWord_sound eFit) (volume_nonneg' _ _)
            _ = _ := by ring
        _ ≤ B*(1-profileValue e)-E := sub_le_sub_right
          (mul_le_mul_of_nonneg_right harmonic hp) _
        _ ≤ _ := lo
    have shift := mul_le_mul_of_nonneg_left minBound scale_pos.le
    rw [value_eq, value_eq] at shift
    rw [Nat.cast_sub fits]
    change ((massWord h e:ℝ)-(s:ℝ))*U ≤ _
    have eq : (scale:ℝ)*(((massWord h e:ℝ)/scale-(s:ℝ)/scale)*U) =
        ((massWord h e:ℝ)-(s:ℝ))*U := by field_simp [scale_pos.ne']
    rwa [eq] at shift
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge fits),Nat.cast_zero,zero_mul]
    exact mul_nonneg scale_pos.le (sum_nonneg (fun r _ => cofactor_nonneg n A r))

end
end OppermannP2.AdaptivePairSliceMass
