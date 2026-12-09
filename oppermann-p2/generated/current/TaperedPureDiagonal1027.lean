import TaperedPureArea1027
import TaperedPureScalar1027
import PureMarkWeightedTerms

/-! Charge the actual pure long-axis prime energy using the tapered area
bound. This is independent of the way the occupied boxes are presented. -/

namespace OppermannP2.TaperedPureDiagonal1027

open Finset Real
open PureMarkEndpointPrices (Y)
open TaperedPureScalar1027 (pivot body diagonalBudget)
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open PureMarkRay1230 (eta)
open PureMarkWeightedGeometry (areaTerm)
open PureMarkWeightedTerms (amplitude)
open private taper_eq amplitude_nonneg clip_le root_le from PureMarkWeightedTerms
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

theorem diagonal_sum (T : Finset Cell) {h r : ℝ} (height : 988 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,0 < x.1 ∧ (x.1:ℝ) ≤ Y*h)
    (weighted : ∀ x∈T,4*(x.1:ℝ)+x.2 ≤ (28/29+2*Y)*h) :
    (∑ x∈T,amplitude h x*WeightedAreaDiagonal.price (2^(x.1-1)) (2^x.2) r
      (eta 0.4 (h*log 2)^2/(2^x.1:ℕ))) ≤ r*diagonalBudget h := by
  let U : ℝ := Y*h-pivot h
  let C := r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*(2*eta 0.4 (h*log 2))/(Y*h)
  have hp : 0 < h := by linarith only [height]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have Yp : 0 < Y := by norm_num [Y]
  have e0 : 0 ≤ eta 0.4 (h*log 2) := sqrt_nonneg _
  have F0 : 0 ≤ ShiftedIdentityMoments.diagonalFactor 0.4949 h := by
    unfold ShiftedIdentityMoments.diagonalFactor
    have := (dyad_pos (-h/4)).le
    positivity
  have C0 : 0 ≤ C := by unfold C; positivity
  have each (x : Cell) (hx : x∈T) :
      amplitude h x*WeightedAreaDiagonal.price (2^(x.1-1)) (2^x.2) r
        (eta 0.4 (h*log 2)^2/(2^x.1:ℕ)) ≤
      C*((Y*h-(x.1:ℝ))*dyad ((x.1:ℝ)/2)*areaTerm ((x.1:ℝ)+x.2-h/2+2.16)) := by
    let M : ℝ := (2^x.1:ℕ)
    let A : ℝ := (x.1:ℝ)+x.2
    let E := eta 0.4 (h*log 2)^2/M
    have mp : 0 < M := by unfold M; positivity
    have E0 : 0 ≤ E := by unfold E; positivity
    have w0 := amplitude_nonneg hp (long x hx).2
    have w := WeightedAreaDiagonal.price_le (E:=E) (i:=(x.1:ℝ)) x (long x hx).1 rad E0 le_rfl
    dsimp only at w
    have eq : sqrt (4*M*E) = 2*eta 0.4 (h*log 2) := by
      rw [show 4*M*E=(2*eta 0.4 (h*log 2))^2 by unfold E; field_simp; ring,
        sqrt_sq (by positivity)]
    change _ ≤ r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
      (dyad ((x.1:ℝ)/2)*sqrt (4*M*E)*WeightedAreaDiagonal.clipBound A h*
        WeightedAreaDiagonal.rootBound (x.1:ℝ) A h) at w
    rw [eq] at w
    have taper : amplitude h x ≤ (Y*h-(x.1:ℝ))/(Y*h) := by
      unfold amplitude
      exact (min_le_left ..).trans_eq (taper_eq hp _)
    have taper0 : 0 ≤ (Y*h-(x.1:ℝ))/(Y*h) :=
      div_nonneg (sub_nonneg.mpr (long x hx).2) (mul_nonneg Yp.le hp.le)
    have cw := clip_le A h
    have rootB := root_le (x.1:ℝ) A h
    have d0 := (dyad_pos ((x.1:ℝ)/2)).le
    have d1 := (dyad_pos ((3/2:ℝ)*(A-h/2+2.16))).le
    have c0 : 0 ≤ WeightedAreaDiagonal.clipBound A h := by
      unfold WeightedAreaDiagonal.clipBound
      have := (dyad_pos ((3/2:ℝ)*(A-h/2))).le
      positivity
    have r0 : 0 ≤ WeightedAreaDiagonal.rootBound (x.1:ℝ) A h := sqrt_nonneg _
    calc
      _ ≤ amplitude h x*(r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
          (dyad ((x.1:ℝ)/2)*(2*eta 0.4 (h*log 2))*WeightedAreaDiagonal.clipBound A h*
            WeightedAreaDiagonal.rootBound (x.1:ℝ) A h)) := mul_le_mul_of_nonneg_left w w0
      _ ≤ (Y*h-(x.1:ℝ))/(Y*h)*(r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
          (dyad ((x.1:ℝ)/2)*(2*eta 0.4 (h*log 2))*min 1 (dyad ((3/2:ℝ)*(A-h/2+2.16)))*
            (2.27+0.074*max 0 (A-h/2+2.16)))) := by gcongr
      _ = _ := by unfold C areaTerm A; ring
  have gap : Y*h-U=pivot h := by unfold U; ring
  have Upos : 0 ≤ U := by
    unfold U pivot Y
    linarith only [height]
  have sum := TaperedPureArea1027.sum_area T Upos
    (by rw [gap]; exact TaperedPureScalar1027.pivot_lower_988 height)
    (c:=-h/2+2.16) (fun x hx => by
      refine ⟨?_,(long x hx).2⟩
      dsimp only [U]
      unfold pivot
      have bound := weighted x hx
      linarith only [bound])
  have exactCap : C*(dyad (U/2)*body (pivot h)) = r*diagonalBudget h := by
    unfold C diagonalBudget U ShiftedIdentityMoments.diagonalFactor
    rw [show (Y*h-pivot h)/2 = (Y/2)*h-pivot h/2 by ring,
      show (Y/2-1/4)*h-pivot h/2= -h/4+((Y/2)*h-pivot h/2) by ring,dyad_add]
    ring
  refine (sum_le_sum each).trans ?_
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left _ C0).trans_eq exactCap
  rw [body,←gap]
  simpa only [neg_div,sub_eq_add_neg,add_assoc] using sum

#print axioms diagonal_sum

end
end OppermannP2.TaperedPureDiagonal1027
