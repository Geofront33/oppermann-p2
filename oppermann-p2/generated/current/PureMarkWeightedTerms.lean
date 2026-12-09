import PureMarkWeightedGeometry
import PureMarkEndpointPrices
import WeightedAreaDiagonal
import Batteries.Tactic.OpenPrivate

/-! The four terms of the original weighted tent, expressed as one
clipped diagonal and three dyadic monomials. -/

namespace OppermannP2.PureMarkWeightedTerms

open Finset Real PureMarkEndpointPrices
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open PureMarkRay1230 (eta)
open PureMarkWeightedGeometry (areaTerm sum_area)
open private dyad_pos dyad_add dyad_rpow cast_axis G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private axis_scaling G_one threeQuarters_coefficient_le from ImprovedInverseMoments
open private half_coefficient from FeeWeightedInverse
open scoped Classical

noncomputable section

private theorem axis_power (k : Cell) (li : 0 < k.1) : 2*2^(k.1-1) = (2:ℕ)^k.1 := by
  rw [mul_comm,←pow_succ,show k.1-1+1=k.1 by omega]

private theorem split_price (P N : ℕ) {X r t : ℝ} (pp : 0 < P) (t0 : 0 ≤ t) :
    let M := 2*P
    let E := t^2/(M:ℝ)
    ShiftedIdentityTensor.weightedEnergyPrice P N X r (1/2) E =
      WeightedAreaDiagonal.price P N r E +
        r*(2*t)*(ShiftedIdentityTensor.positivePrice M N X r (1/2)+
          ImprovedIdentityInverse.normalizedPrice M N X r (1/2)) := by
  intro M E
  let F := 1/(4*(M:ℝ))
  have m0 : (0:ℝ) < M := by dsimp [M]; positivity
  have eq : E = (2*t)^2*F := by unfold E F; field_simp; ring
  have i (ρ : ℝ) : ImprovedFrequencyBlockPowers.inverseBase M N (X/2) E ρ =
      2*t*ImprovedFrequencyBlockPowers.inverseBase M N (X/2) F ρ := by
    unfold ImprovedFrequencyBlockPowers.inverseBase
    rw [eq,mul_assoc ((2*t)^2),sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0 ≤ 2*t)]
    ring
  have j (ρ : ℝ) : ScoreSieveFrequencyBoxExperiment.positive M N (X/2) E ρ =
      2*t*ScoreSieveFrequencyBoxExperiment.positive M N (X/2) F ρ := by
    unfold ScoreSieveFrequencyBoxExperiment.positive
    rw [eq,show (2*t)^2*F*32*sqrt (2*(X/2)/(M*N)) =
        (2*t)^2*(F*32*sqrt (2*(X/2)/(M*N))) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0 ≤ 2*t)]
    ring
  unfold ShiftedIdentityTensor.weightedEnergyPrice WeightedAreaDiagonal.price
    ShiftedIdentityTensor.positivePrice ImprovedIdentityInverse.normalizedPrice
    ImprovedFrequencyBlockPowers.threeQuartersPrice
  dsimp only
  rw [i,j]
  unfold F
  ring

/-! The geometric moment with a lower long bound is the same deficit sum
as the ordinary upper moment after reflecting the long coordinate. -/
theorem mixed_lower (T : Finset Cell) {u top lower : ℝ} (up : 0 < u) (t0 : 0 ≤ top)
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ top) (left : ∀ x∈T,lower ≤ (x.1:ℝ)) :
    (∑ x∈T,dyad ((1-u)*(x.1:ℝ)+x.2)) ≤
      2*PrefixCrossedMomentsAudit.G u*dyad (top-u*lower) := by
  let L := ⌈lower⌉₊
  let D := ⌊top⌋₊
  let idx (x : Cell) : Cell := (D-(x.1+x.2),x.1-L)
  have lo (x : Cell) (hx : x∈T) : L ≤ x.1 := Nat.ceil_le.mpr (left x hx)
  have hi (x : Cell) (hx : x∈T) : x.1+x.2 ≤ D :=
    Nat.le_floor (by push_cast; exact area x hx)
  have inject : Set.InjOn idx T := by
    intro x hx y hy eq
    have f := congrArg Prod.fst eq
    have s := congrArg Prod.snd eq
    change D-(x.1+x.2)=D-(y.1+y.2) at f
    change x.1-L=y.1-L at s
    exact Prod.ext (by have := lo x hx; have := lo y hy; omega)
      (by have := lo x hx; have := lo y hy; have := hi x hx; have := hi y hy; omega)
  have p (x : Cell) (hx : x∈T) : dyad ((1-u)*(x.1:ℝ)+x.2) ≤
      dyad (top-u*lower)*(((1:ℝ)/2)^(idx x).1*(dyad (-u))^(idx x).2) := by
    have ex : (1-u)*(x.1:ℝ)+x.2 = (D:ℝ)-u*L-(idx x).1-u*(idx x).2 := by
      unfold idx
      rw [Nat.cast_sub (hi x hx),Nat.cast_sub (lo x hx),Nat.cast_add]
      ring
    have DL : (D:ℝ)-u*L ≤ top-u*lower :=
      sub_le_sub (Nat.floor_le t0) (mul_le_mul_of_nonneg_left (Nat.le_ceil lower) up.le)
    rw [ex]
    have showDy (j : ℕ) (v : ℝ) : dyad (v*(j:ℝ))=(dyad v)^j := by
      unfold dyad
      rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]
    rw [show ((D:ℝ)-u*L-(idx x).1-u*(idx x).2) =
        ((D:ℝ)-u*L)+((-1:ℝ)*(idx x).1+(-u)*(idx x).2) by ring,
      dyad_add _ (_+_),dyad_add,showDy,showDy]
    have half : dyad (-1) = (1:ℝ)/2 := by unfold dyad; norm_num
    rw [half]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) DL)
      (mul_nonneg (by positivity) (pow_nonneg (dyad_pos _).le _))
  have u1 : dyad (-u) < 1 := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (neg_lt_zero.mpr up)).trans_eq (rpow_zero _)
  calc
    _ ≤ ∑ x∈T,dyad (top-u*lower)*(((1:ℝ)/2)^(idx x).1*(dyad (-u))^(idx x).2) := sum_le_sum p
    _ = dyad (top-u*lower)*∑ x∈T.image idx,((1:ℝ)/2)^x.1*(dyad (-u))^x.2 := by
      rw [sum_image inject,mul_sum]
    _ ≤ dyad (top-u*lower)*(1/((1-1/2)*(1-dyad (-u)))) := by
      apply mul_le_mul_of_nonneg_left _ (dyad_pos _).le
      simpa only [pow_zero] using ScoreSieveShellEnvelope.geometric_tail (T.image idx)
        (by norm_num : (0:ℝ)≤1/2) (by norm_num) (dyad_pos _).le u1 0 (fun _ _ => Nat.zero_le _)
    _ = _ := by
      unfold PrefixCrossedMomentsAudit.G
      have d := (sub_pos.mpr u1).ne'
      field_simp [d] <;> ring

def amplitude (h : ℝ) (x : Cell) : ℝ := min (1-(263/125:ℝ)*(x.1:ℝ)/h) 0.1584

private theorem taper_eq {h : ℝ} (hp : 0 < h) (x : Cell) :
    1-(263/125:ℝ)*(x.1:ℝ)/h = (Y*h-(x.1:ℝ))/(Y*h) := by
  unfold Y
  field_simp [hp.ne']

private theorem amplitude_nonneg {h : ℝ} (hp : 0 < h) {x : Cell} (top : (x.1:ℝ) ≤ Y*h) :
    0 ≤ amplitude h x := by
  unfold amplitude
  rw [taper_eq hp]
  exact le_min (div_nonneg (sub_nonneg.mpr top) (mul_nonneg (by norm_num [Y]) hp.le)) (by norm_num)

private theorem clip_le (a h : ℝ) : WeightedAreaDiagonal.clipBound a h ≤
    min 1 (dyad ((3/2:ℝ)*(a-h/2+2.16))) := by
  have tiny : dyad (-2.16) ≤ 0.224 :=
    dyad_bound (-2.16) 0.224 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have one : dyad (-2.16)*dyad 2.16 = 1 := by rw [←dyad_add,show (-2.16:ℝ)+2.16=0 by norm_num]; exact rpow_zero _
  have rad : (11/5:ℝ)/0.4949 ≤ dyad 2.16 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<0.4949)).mpr
    calc
      _ = ((11/5:ℝ)*dyad (-2.16))*dyad 2.16 := by rw [mul_assoc,one,mul_one]
      _ ≤ 0.4949*dyad 2.16 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left tiny (by norm_num)).trans
        (show (11/5:ℝ)*0.224 ≤ 0.4949 by norm_num))
        (dyad_pos _).le
      _ = _ := mul_comm _ _
  have rpow := rpow_le_rpow (show 0 ≤ (11/5:ℝ)/0.4949 by norm_num) rad (by norm_num : (0:ℝ)≤3/2)
  rw [dyad_rpow] at rpow
  unfold WeightedAreaDiagonal.clipBound
  apply min_le_min_left
  refine (mul_le_mul_of_nonneg_right rpow (dyad_pos _).le).trans_eq ?_
  rw [←dyad_add]
  congr 1
  ring

private theorem root_le (i a h : ℝ) : WeightedAreaDiagonal.rootBound i a h ≤
    2.27+0.074*max 0 (a-h/2+2.16) := by
  let y := max 0 (a-h/2+2.16)
  have y0 : 0 ≤ y := le_max_left _ _
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have major : max 0 (a-h/2) ≤ y := max_le_max_left _ (by linarith)
  have edge := min_le_right ((a-i)*log 2) (2.81+max 0 (a-h/2)*log 2)
  have logMajor := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le y0
  have rootMajor := mul_le_mul_of_nonneg_right major l2
  unfold WeightedAreaDiagonal.rootBound
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  change _ ≤ (2.27+0.074*y)^2
  nlinarith only [edge,logMajor,rootMajor,sq_nonneg y,y0]

theorem diagonal_sum (T : Finset Cell) {h r : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,0 < x.1 ∧ (x.1:ℝ) ≤ Y*h)
    (weighted : ∀ x∈T,2*(x.1:ℝ)+x.2 ≤ (28/29:ℝ)*h) :
    (∑ x∈T,amplitude h x*WeightedAreaDiagonal.price (2^(x.1-1)) (2^x.2) r
      (eta 0.4 (h*log 2)^2/(2^x.1:ℕ))) ≤ r*diagonalBudget h := by
  let U : ℝ := (28/29-1/2)*h+2.16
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
  have gap : Y*h-U=heightGap h := by unfold U heightGap; ring
  have atT := sum_area (U:=U) (Y:=Y*h) (c:=-h/2+2.16) T (by unfold U; positivity)
    (by rw [gap]; exact height_gap_lower height) (fun x hx =>
      ⟨by dsimp [U]; linarith only [weighted x hx],(long x hx).2⟩)
  have calibrated : C*(dyad (U/2)*(PureMarkCubicMoment.c0 (Y*h-U)+2*(Y*h-U)*2.27*1.547)) =
      r*diagonalBudget h := by
    have shape : dyad (-h/4)*dyad (U/2) = dyad 1.08*dyad (-(1/58:ℝ)*h) := by
      rw [←dyad_add,←dyad_add]
      congr 1
      unfold U
      ring
    unfold C diagonalBudget ShiftedIdentityMoments.diagonalFactor
    rw [gap]
    let K := r*(6.27/4)*sqrt (1/2:ℝ)*(0.4949:ℝ)^(-(1/2):ℝ)*eta 0.4 (h*log 2)/(Y*h)*
      (PureMarkCubicMoment.c0 (heightGap h)+2*heightGap h*2.27*1.547)
    calc
      _ = K*(dyad (-h/4)*dyad (U/2)) := by unfold K; ring
      _ = _ := by rw [shape]; unfold K; ring
  calc
    _ ≤ ∑ x∈T,C*((Y*h-(x.1:ℝ))*dyad ((x.1:ℝ)/2)*areaTerm ((x.1:ℝ)+x.2-h/2+2.16)) := sum_le_sum each
    _ ≤ C*(dyad (U/2)*(PureMarkCubicMoment.c0 (Y*h-U)+2*(Y*h-U)*2.27*1.547)) := by
      rw [←mul_sum]
      simp_rw [show ∀ a b : ℝ, a+b-h/2+2.16=a+b+(-h/2+2.16) by intro a b; ring]
      exact mul_le_mul_of_nonneg_left atT C0
    _ = _ := calibrated

theorem positive_sum_of_pos (T : Finset Cell) {h r : ℝ} (hp : 0 < h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,(x.1:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h) :
    (∑ x∈T,amplitude h x*(r*(2*eta 0.4 (h*log 2)))*
      ShiftedIdentityTensor.positivePrice (2^x.1) (2^x.2) (dyad h) r (1/2)) ≤ r*positiveBudget h := by
  let F := ShiftedIdentityMoments.positiveFactor 0.4949 h
  let η := eta 0.4 (h*log 2)
  let C := r*(2*η)*0.1584*F*(1/2)
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have e0 : 0 ≤ η := sqrt_nonneg _
  have F0 : 0 ≤ F := by
    unfold F ShiftedIdentityMoments.positiveFactor
    have := (dyad_pos (-3*h/8)).le
    positivity
  have C0 : 0 ≤ C := by unfold C; positivity
  have each (x : Cell) (hx : x∈T) :
      amplitude h x*(r*(2*η))*ShiftedIdentityTensor.positivePrice (2^x.1) (2^x.2) (dyad h) r (1/2) ≤
        C*dyad ((1/2:ℝ)*x.1+x.2) := by
    have w0 := amplitude_nonneg hp (long x hx).1
    have w : amplitude h x ≤ 0.1584 := min_le_right ..
    have p := ShiftedIdentityMoments.positive_le x (rho:=1/2) (by norm_num) (by norm_num) rad
    change _ ≤ F*((1/2)*dyad ((1/2:ℝ)*x.1+x.2)) at p
    have base0 : 0 ≤ F*((1/2:ℝ)*dyad ((1/2:ℝ)*x.1+x.2)) := mul_nonneg F0
      (mul_nonneg (by norm_num) (dyad_pos _).le)
    calc
      _ ≤ amplitude h x*(r*(2*η))*(F*((1/2)*dyad ((1/2:ℝ)*x.1+x.2))) :=
        mul_le_mul_of_nonneg_left p (by positivity)
      _ ≤ 0.1584*(r*(2*η))*(F*((1/2)*dyad ((1/2:ℝ)*x.1+x.2))) := by gcongr
      _ = _ := by unfold C; ring
  have geom := mixed_lower T (u:=1/2) (lower:=0.4*h-1) (by norm_num) (by positivity) area
    (fun x hx => (long x hx).2)
  rw [show (1-(1/2:ℝ))=1/2 by norm_num] at geom
  have freq : dyad (-3*h/8)*dyad (0.55*h-(1/2:ℝ)*(0.4*h-1)) = dyad (-0.025*h+1/2) := by
    rw [←dyad_add]
    congr 1
    ring
  calc
    _ ≤ ∑ x∈T,C*dyad ((1/2:ℝ)*x.1+x.2) := sum_le_sum each
    _ ≤ C*(2*PrefixCrossedMomentsAudit.G (1/2)*dyad (0.55*h-(1/2:ℝ)*(0.4*h-1))) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left geom C0
    _ = _ := by
      unfold C F ShiftedIdentityMoments.positiveFactor positiveBudget η
      rw [←freq]
      ring

theorem positive_sum (T : Finset Cell) {h r : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,(x.1:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h) :
    (∑ x∈T,amplitude h x*(r*(2*eta 0.4 (h*log 2)))*
      ShiftedIdentityTensor.positivePrice (2^x.1) (2^x.2) (dyad h) r (1/2)) ≤ r*positiveBudget h :=
  positive_sum_of_pos T (by linarith only [height]) rad long area

private theorem inverse_sum_unweighted (T : Finset Cell) {h r : ℝ} (h0 : 0 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h) :
    (∑ x∈T,ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (1/2)) ≤
      400*dyad (-0.05*h)+128*(h+1)*dyad (-0.075*h) := by
  let C₁ : ℝ := (2*sqrt 2*6.27*(1/2))/(0.4949:ℝ)^(1/2:ℝ)
  let C₂ : ℝ := (4*15.2*(1/2))/(0.4949:ℝ)^(3/4:ℝ)
  have c10 : 0 ≤ C₁ := by unfold C₁; positivity
  have c20 : 0 ≤ C₂ := by unfold C₂; positivity
  have radius : 0.4949*sqrt (dyad h) ≤ r := by
    rw [sqrt_eq_rpow,dyad_rpow,show h*(1/2:ℝ)=h/2 by ring]
    exact rad
  have each (x : Cell) (hx : x∈T) :
      ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (1/2) ≤
        C₁*dyad (-h/2)*dyad ((3/4:ℝ)*x.1+x.2)+C₂*dyad (-(5/8:ℝ)*h)*dyad ((x.1:ℝ)+x.2) := by
    have le := ImprovedIdentityInverse.normalized_price_le (2^x.1) (2^x.2) (by positivity)
      (by positivity) (dyad_pos _) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) radius
    have l := axis_scaling x (a:=3/4) (b:=1) (c:=1/2) (h:=h)
    have rr := axis_scaling x (a:=1) (b:=1) (c:=5/8) (h:=h)
    simp only [rpow_one,one_mul] at l rr
    refine le.trans_eq ?_
    calc
      _ = C₁*(((2^x.1:ℕ):ℝ)^(3/4:ℝ)*((2^x.2:ℕ):ℝ)/(dyad h)^(1/2:ℝ))+
          C₂*(((2^x.1:ℕ):ℝ)*((2^x.2:ℕ):ℝ)/(dyad h)^(5/8:ℝ)) := by unfold C₁ C₂; ring
      _ = _ := by
        rw [l,rr,
          show (3/4:ℝ)*x.1+x.2-(1/2:ℝ)*h = ((3/4:ℝ)*x.1+x.2)+(-h/2) by ring,
          show (x.1:ℝ)+x.2-(5/8:ℝ)*h = ((x.1:ℝ)+x.2)+(-(5/8:ℝ)*h) by ring,
          dyad_add ((3/4:ℝ)*x.1+x.2),dyad_add ((x.1:ℝ)+x.2)]
        ring
  have first := mixed_lower T (u:=1/4) (lower:=0.4*h-1) (by norm_num) (by positivity) area long
  rw [show (1-(1/4:ℝ))=3/4 by norm_num] at first
  have jcap (x : Cell) (hx : x∈T) : (x.2:ℝ) ≤ h :=
    by linarith only [h0,area x hx,Nat.cast_nonneg (α:=ℝ) x.1]
  have sec := ImprovedInverseMoments.level_moment T (rho:=fun _ => 1) (a:=1) (by norm_num) h0
    area jcap (fun _ _ => le_rfl)
  simp only [one_mul,G_one] at sec
  have cone : C₁ ≤ 12.65 := by
    unfold C₁
    convert mul_le_mul_of_nonneg_right half_coefficient (by norm_num : (0:ℝ)≤1/2) using 1 <;> ring
  have ctwo : C₂ ≤ 64 := by
    unfold C₂
    convert mul_le_mul_of_nonneg_right threeQuarters_coefficient_le (by norm_num : (0:ℝ)≤1/2) using 1 <;> ring
  have geo : PrefixCrossedMomentsAudit.G (1/4) ≤ 6.2853 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_quarter
  have shift : dyad (1/4) ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one _)
  have p₁ : C₁*2*PrefixCrossedMomentsAudit.G (1/4)*dyad (1/4) ≤ 400 := by
    have g0 := (G_pos (by norm_num : (0:ℝ)<1/4)).le
    have d0 := (dyad_pos (1/4)).le
    calc
      _ ≤ (12.65:ℝ)*2*6.2853*2 := by gcongr
      _ ≤ _ := by norm_num
  have p₂ : C₂*2 ≤ 128 := by linarith only [ctwo]
  have d₁ : dyad (-h/2)*dyad (0.55*h-(1/4:ℝ)*(0.4*h-1)) = dyad (1/4)*dyad (-0.05*h) := by
    rw [←dyad_add,←dyad_add]
    congr 1
    ring
  have d₂ : dyad (-(5/8:ℝ)*h)*dyad (0.55*h) = dyad (-0.075*h) := by
    rw [←dyad_add]
    congr 1
    ring
  calc
    _ ≤ ∑ x∈T,(C₁*dyad (-h/2)*dyad ((3/4:ℝ)*x.1+x.2)+
        C₂*dyad (-(5/8:ℝ)*h)*dyad ((x.1:ℝ)+x.2)) := sum_le_sum each
    _ ≤ C₁*dyad (-h/2)*(2*PrefixCrossedMomentsAudit.G (1/4)*dyad (0.55*h-(1/4:ℝ)*(0.4*h-1)))+
        C₂*dyad (-(5/8:ℝ)*h)*(dyad (0.55*h)*2*(h+1)) := by
      simp only [sum_add_distrib,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left first (mul_nonneg c10 (dyad_pos _).le))
        (mul_le_mul_of_nonneg_left sec (mul_nonneg c20 (dyad_pos _).le))
    _ = (C₁*2*PrefixCrossedMomentsAudit.G (1/4)*dyad (1/4))*dyad (-0.05*h)+
        (C₂*2)*(h+1)*dyad (-0.075*h) := by
      calc
        _ = (C₁*2*PrefixCrossedMomentsAudit.G (1/4))*
            (dyad (-h/2)*dyad (0.55*h-(1/4:ℝ)*(0.4*h-1)))+
            (C₂*2*(h+1))*(dyad (-(5/8:ℝ)*h)*dyad (0.55*h)) := by ring
        _ = _ := by rw [d₁,d₂]; ring
    _ ≤ _ := by
      have d10 := (dyad_pos (-0.05*h)).le
      have d20 := (dyad_pos (-0.075*h)).le
      gcongr

theorem inverse_sum_of_nonneg (T : Finset Cell) {h r : ℝ} (h0 : 0 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h) :
    (∑ x∈T,amplitude h x*(r*(2*eta 0.4 (h*log 2)))*
      ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (1/2)) ≤ r*inverseBudget h := by
  let η := eta 0.4 (h*log 2)
  let C := (0.1584:ℝ)*(r*(2*η))
  let I (x : Cell) := ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (1/2)
  have e0 : 0 ≤ η := sqrt_nonneg _
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have C0 : 0 ≤ C := by unfold C; positivity
  have p (x : Cell) : 0 ≤ I x := by
    unfold I
    rw [ImprovedIdentityInverse.normalized_price_eq _ _ (by positivity) (by positivity) (dyad_pos _) rp]
    have d0 := (dyad_pos h).le
    positivity
  have sumI := inverse_sum_unweighted T h0 rad long area
  calc
    _ ≤ ∑ x∈T,C*I x := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) (p x)
    _ ≤ C*(400*dyad (-0.05*h)+128*(h+1)*dyad (-0.075*h)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left sumI C0
    _ ≤ _ := by
      unfold C η inverseBudget
      have d10 := (dyad_pos (-0.05*h)).le
      have d20 := (dyad_pos (-0.075*h)).le
      nlinarith only [mul_nonneg (by positivity : 0 ≤ r*eta 0.4 (h*log 2)) d10,
        mul_nonneg (by positivity : 0 ≤ r*eta 0.4 (h*log 2)*(h+1)) d20]

theorem inverse_sum (T : Finset Cell) {h r : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (long : ∀ x∈T,0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h) :
    (∑ x∈T,amplitude h x*(r*(2*eta 0.4 (h*log 2)))*
      ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (1/2)) ≤ r*inverseBudget h :=
  inverse_sum_of_nonneg T (by linarith only [height]) rad long area

def boxPrice (h r : ℝ) (x : Cell) : ℝ :=
  amplitude h x*ShiftedIdentityTensor.weightedEnergyPrice (2^(x.1-1)) (2^x.2) (dyad h) r
    (1/2) (eta 0.4 (h*log 2)^2/(2^x.1:ℕ))

theorem sum_full_with_diagonal (T : Finset Cell) {h r : ℝ} (hp : 0 < h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (index : ∀ x∈T,0 < x.1)
    (long : ∀ x∈T,(x.1:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h)
    {D : ℝ} (diagonal : (∑ x∈T,amplitude h x*WeightedAreaDiagonal.price
      (2^(x.1-1)) (2^x.2) r (eta 0.4 (h*log 2)^2/(2^x.1:ℕ))) ≤ r*D) :
    (∑ x∈T,boxPrice h r x) ≤ r*(D+positiveBudget h+inverseBudget h) := by
  have η0 : 0 ≤ eta 0.4 (h*log 2) := sqrt_nonneg _
  let d (x : Cell) := amplitude h x*WeightedAreaDiagonal.price (2^(x.1-1)) (2^x.2) r
    (eta 0.4 (h*log 2)^2/(2^x.1:ℕ))
  let p (x : Cell) := amplitude h x*(r*(2*eta 0.4 (h*log 2)))*
      ShiftedIdentityTensor.positivePrice (2^x.1) (2^x.2) (dyad h) r (1/2)
  let v (x : Cell) := amplitude h x*(r*(2*eta 0.4 (h*log 2)))*
      ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (1/2)
  have eq (x : Cell) (hx : x∈T) : boxPrice h r x = d x+p x+v x := by
    have split := split_price (2^(x.1-1)) (2^x.2) (X:=dyad h) (r:=r) (by positivity) η0
    dsimp only at split
    rw [axis_power x (index x hx)] at split
    unfold boxPrice d p v
    rw [split]
    ring
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib]
  have cap := add_le_add (add_le_add diagonal
    (positive_sum_of_pos T hp rad long area))
    (inverse_sum_of_nonneg T hp.le rad (fun x hx => (long x hx).2) area)
  exact cap.trans_eq (by ring)

theorem sum_full (T : Finset Cell) {h r : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r)
    (index : ∀ x∈T,0 < x.1)
    (long : ∀ x∈T,(x.1:ℝ) ≤ Y*h ∧ 0.4*h-1 ≤ (x.1:ℝ))
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*h)
    (weighted : ∀ x∈T,2*(x.1:ℝ)+x.2 ≤ (28/29:ℝ)*h) :
    (∑ x∈T,boxPrice h r x) ≤ r*(diagonalBudget h+positiveBudget h+inverseBudget h) :=
  sum_full_with_diagonal T (by linarith only [height]) rad index long area
    (diagonal_sum T height rad (fun x hx => ⟨index x hx,(long x hx).1⟩) weighted)

#print axioms mixed_lower
#print axioms diagonal_sum
#print axioms positive_sum
#print axioms inverse_sum
#print axioms sum_full_with_diagonal
#print axioms sum_full

end
end OppermannP2.PureMarkWeightedTerms
