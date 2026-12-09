import EmptyMiddleTensor1230
import PositiveNarrowInverse
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.EmptyMiddleRay1230

open Finset Real LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open EmptyMiddleTensor1230 (piece uniformWeight primeCost)
open PositiveNarrowTransport (rho rho_nonneg rho_le_one)
open PositiveNarrowVector (density density_nonneg q)
open ShiftedIdentityTensor (boxPrice diagonalPrice positivePrice)
open ShiftedIdentityMoments (diagonalBudget diagonalFactor diagonalMoment positiveFactor positiveMoment)
open private dyad_add dyad_pos dyad_order G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound inverse_rpow_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private ratio_bound geom_bound from PositiveNarrowVector

noncomputable section

def positiveBudget (h : ℝ) : ℝ :=
  24.6*sqrt 2*(0.4949:ℝ)^(-5/4:ℝ)*dyad (-0.0208*h)*PrefixCrossedMomentsAudit.G (1/2)*0.06521

private theorem ratio_power (k : ℕ) : dyad (-(k:ℝ)/2) ≤ (q:ℝ)^k := by
  have e : dyad (-(k:ℝ)/2) = dyad (-(1/2:ℝ))^k := by
    unfold dyad
    rw [show -(k:ℝ)/2= -(1/2:ℝ)*(k:ℝ) by ring,rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]
  rw [e]
  exact pow_le_pow_left₀ (dyad_pos _).le ratio_bound k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem rational_sum : (∑ k∈range 42,density k*q^k)+q^42/(1-q) ≤ (0.06521:ℚ) := by
  decide +kernel

private theorem density_sum :
    (∑ k∈range 42,(density k:ℝ)*dyad (-(k:ℝ)/2))+dyad (-(42:ℝ)/2)*PrefixCrossedMomentsAudit.G (1/2)
      ≤ 0.06521 := by
  have w : (∑ k∈range 42,(density k:ℝ)*dyad (-(k:ℝ)/2)) ≤
      ∑ k∈range 42,(density k:ℝ)*(q:ℝ)^k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ratio_power k) (density_nonneg k)
  have v := mul_le_mul (ratio_power 42) geom_bound (G_pos (by norm_num)).le
    (show 0 ≤ (q:ℝ)^42 by norm_num [q])
  have bound := (Rat.cast_le (K:=ℝ)).mpr rational_sum
  rw [show ((0.06521:ℚ):ℝ)=0.06521 by norm_num] at bound
  exact (add_le_add w v).trans (by
    simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_sub,
      Rat.cast_inv,Rat.cast_one,div_eq_mul_inv] using bound)

theorem positive_sum {h r : ℝ} (radius : (0.4949:ℝ)*dyad (h/2) ≤ r)
    (T : Finset Cell) (d : Cell → ℝ) (d0 : ∀ x∈T,0≤d x)
    (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*h ∧ (x.1:ℝ)+x.2 ≤ 0.55*h)
    (cap : ∀ x∈T,let k := ⌊0.1584*h-(x.2:ℝ)⌋₊
      d x ≤ if k<42 then (density k:ℝ) else 1) :
    (∑ x∈T,positivePrice (2^x.1) (2^x.2) (dyad h) r (d x)) ≤ positiveBudget h := by
  have crossed := PositiveNarrowRay.crossed_positive T valid 0 42
    (fun k => (density k:ℝ)) (fun _ => 0) density_nonneg (fun _ => le_rfl) d
    (by intro x hx; simpa only [Nat.not_lt_zero,ite_false,mul_one] using cap x hx)
  have shape : (0.55*h+0.1584*h)/2=0.3542*h := by ring
  have pow0 : dyad (-(0:ℝ)/2)=1 := by norm_num [dyad]
  simp only [shape,Nat.cast_zero,pow0,zero_add,mul_one] at crossed
  have crossedPaid := crossed.trans (mul_le_mul_of_nonneg_left density_sum
    (mul_nonneg (dyad_pos _).le (G_pos (by norm_num)).le))
  let F := positiveFactor 0.4949 h
  have F0 : 0 ≤ F := by unfold F positiveFactor; have := (dyad_pos (-3*h/8)).le; positivity
  calc
    _ ≤ ∑ x∈T,F*(d x*dyad ((x.1:ℝ)/2+x.2)) := by
      apply sum_le_sum
      intro x hx
      simpa only [F,positiveMoment,show ∀ a:ℝ,(1/2:ℝ)*a=a/2 by intro a; ring] using
        ShiftedIdentityMoments.positive_le x (by norm_num) (d0 x hx) radius
    _ ≤ F*(dyad (0.3542*h)*PrefixCrossedMomentsAudit.G (1/2)*0.06521) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left crossedPaid F0
    _ = _ := by
      unfold F positiveFactor positiveBudget
      rw [show -0.0208*h= -3*h/8+0.3542*h by ring,dyad_add]
      ring

theorem diagonal_sum {h r : ℝ} (h0 : 0 ≤ h) (radius : (0.4949:ℝ)*dyad (h/2) ≤ r)
    (T : Finset Cell) (area : ∀ x∈T,(x.1:ℝ)+x.2≤0.55*h)
    (long : ∀ x∈T,(x.1:ℝ)≤0.4444*h) :
    (∑ x∈T,diagonalPrice (2^x.1) (2^x.2) r) ≤ diagonalBudget h := by
  have raw := ShiftedIdentityMoments.diagonal_sum T h0 radius area (fun x hx =>
    (long x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) h0))
  let F := diagonalFactor 0.4949 h
  have F0 : 0 ≤ F := by
    unfold F diagonalFactor
    have := (dyad_pos (-h/4)).le
    positivity
  calc
    _ ≤ ∑ x∈T,F*diagonalMoment r x := sum_le_sum (fun x _ => ShiftedIdentityMoments.diagonal_le x (by norm_num) radius)
    _ ≤ F*(HeadTailLowScalar.diagonalWidth h*dyad (0.4459*h/2)*3.41422*HeadTailLowScalar.diagonalRoot h) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left raw F0
    _ = _ := by
      unfold F diagonalFactor diagonalBudget
      rw [show -0.02705*h= -h/4+0.4459*h/2 by ring,dyad_add]
      ring

theorem normalized_budget {n : ℕ} (height : 1230 ≤ height2 n) :
    let h := height2 n
    (31/250:ℝ)/0.56*logReference n*(2*uniformWeight*sqrt (primeCost n))*
      (diagonalBudget h+positiveBudget h+PositiveNarrowInverse.inverseBudget h) ≤ 0.000025 := by
  intro h
  let y := h/1230
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 := zero_le_one.trans y1
  have L := PositiveNarrowOccupied.reference_log height
  have lp : 0 < logReference n := (show (0:ℝ)<(PositiveNarrowVector.anchorLowerLog:ℝ) by
    norm_num [PositiveNarrowVector.anchorLowerLog]).trans_le L
  have Lh : logReference n ≤ 853*y := by
    rw [←height2_log]
    have hh := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold h y at *
    linarith only [hh,h0]
  have mark : 2*uniformWeight*sqrt (primeCost n) ≤ 0.205 := by
    have dp : 0 < (31/250:ℝ)*(PositiveNarrowVector.anchorLowerLog:ℝ) := by
      norm_num [PositiveNarrowVector.anchorLowerLog]
    have c := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2.004) dp
      (mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ)≤31/250))
    have square : primeCost n ≤ (0.1385:ℝ)^2 := c.trans (by norm_num [PositiveNarrowVector.anchorLowerLog])
    have bound := (sqrt_le_sqrt square).trans_eq (sqrt_sq (by norm_num : (0:ℝ)≤0.1385))
    exact (mul_le_mul_of_nonneg_left bound (by norm_num [uniformWeight])).trans (by norm_num [uniformWeight])
  have wh : HeadTailLowScalar.diagonalWidth h ≤ 68*y := by
    have eq : h=1230*y := by unfold y; ring
    unfold HeadTailLowScalar.diagonalWidth
    change 0.05*h+3.4+1+1.54693 ≤ 68*y
    linarith only [eq,y1]
  have rt : HeadTailLowScalar.diagonalRoot h ≤ 9*y := by
    have eq : h=1230*y := by unfold y; ring
    have logCap := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (0.0791:ℝ)*h+0.5+3.41422 by positivity)
    have lin : 8+(0.0791*h+0.5+3.41422)*log 2 ≤ 81*y := by
      rw [eq] at logCap ⊢
      linarith only [logCap,y1]
    have yy : y ≤ y*y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right y1 y0
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,lin.trans ?_⟩
    nlinarith only [yy]
  have radD : (0.4949:ℝ)^(-1/2:ℝ) ≤ 1.4215 := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      inverse_rpow_bound (x:=0.4949) (u:=1.4215) (m:=1) (n:=2)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have radP : (0.4949:ℝ)^(-5/4:ℝ) ≤ 2.40910 :=
    inverse_rpow_bound (x:=0.4949) (u:=2.40910) (m:=5) (n:=4)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
  have G : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have sqrt2 : sqrt (2:ℝ) ≤ 1.414214 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have y4 : 0 ≤ y^4 := by positivity
  let d := dyad (-0.02705*h)
  let p := dyad (-0.0208*h)
  let i₁ := dyad (-0.0479*h)
  let i₂ := dyad (-0.075*h)
  have d0 : 0 ≤ d := (dyad_pos _).le
  have p0 : 0 ≤ p := (dyad_pos _).le
  have i10 : 0 ≤ i₁ := (dyad_pos _).le
  have i20 : 0 ≤ i₂ := (dyad_pos _).le
  have G0 := (G_pos (show (0:ℝ)<1/2 by norm_num)).le
  have root0 : 0 ≤ HeadTailLowScalar.diagonalRoot h := sqrt_nonneg _
  have mark0 : 0 ≤ 2*uniformWeight*sqrt (primeCost n) :=
    mul_nonneg (by norm_num [uniformWeight]) (sqrt_nonneg _)
  have D0 : 0 ≤ diagonalBudget h := by
    unfold diagonalBudget HeadTailLowScalar.diagonalWidth
    positivity
  have P0 : 0 ≤ positiveBudget h := by unfold positiveBudget; positivity
  have I0 : 0 ≤ PositiveNarrowInverse.inverseBudget h := by unfold PositiveNarrowInverse.inverseBudget; positivity
  let CD : ℝ := 68*9*3.41422*(6.27/8)*1.4215
  let CP : ℝ := 24.6*1.414214*2.40910*3.41422*0.06521
  have D : diagonalBudget h ≤ CD*y^2*d := by
    unfold diagonalBudget CD
    change _ ≤ _*y^2*dyad (-0.02705*h)
    calc
      _ ≤ (68*y)*3.41422*(9*y)*(6.27/8)*1.4215*dyad (-0.02705*h) := by gcongr
      _ = _ := by ring
  have P : positiveBudget h ≤ CP*p := by
    unfold positiveBudget CP p
    calc
      _ ≤ 24.6*1.414214*2.40910*dyad (-0.0208*h)*3.41422*0.06521 := by gcongr
      _ = _ := by ring
  have dRay : y^3*d ≤ 1e-10 := (FeeWeightedInverse.anchored (h₀:=1230) (rate:=-0.02705)
    (by norm_num) height 3 (by linarith only [Real.log_two_gt_d9])).trans
      (dyad_bound (-33.2715) 1e-10 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have pRay : y*p ≤ 1.9883e-8 := by
    have d := FeeWeightedInverse.anchored (h₀:=1230) (rate:=-0.0208) (by norm_num) height 1
      (by linarith only [Real.log_two_gt_d9])
    rw [pow_one] at d
    exact d.trans (dyad_bound (-25.584) 1.9883e-8 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have i1Ray : y*i₁ ≤ 1.84e-18 := by
    have d := FeeWeightedInverse.anchored (h₀:=1230) (rate:=-0.0479) (by norm_num) height 1
      (by linarith only [Real.log_two_gt_d9])
    rw [pow_one] at d
    exact d.trans (dyad_bound (-58.917) 1.84e-18 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have i2Ray : y^2*i₂ ≤ 2.1e-28 := by
    have d := FeeWeightedInverse.anchored (h₀:=1230) (rate:=-0.075) (by norm_num) height 2
      (by linarith only [Real.log_two_gt_d9])
    refine d.trans ((dyad_order (show (-0.075:ℝ)*1230≤ -92 by norm_num)).trans ?_)
    unfold dyad
    rw [show (-92:ℝ)=((-92:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  let C : ℝ := (31/250)/0.56*853*0.205
  calc
    _ ≤ (31/250:ℝ)/0.56*(853*y)*0.205*
        (CD*y^2*d+CP*p+PositiveNarrowInverse.inverseBudget h) := by gcongr
    _ = C*(CD*(y^3*d)+CP*(y*p)+400*(y*i₁)+(256*1230)*(y^2*i₂)) := by
      unfold C PositiveNarrowInverse.inverseBudget
      change (31/250:ℝ)/0.56*(853*y)*0.205*(CD*y^2*d+CP*p+(400*i₁+256*h*i₂)) = _
      rw [show h=1230*y by unfold y; ring]
      ring
    _ ≤ C*(CD*1e-10+CP*1.9883e-8+400*1.84e-18+(256*1230)*2.1e-28) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold C; norm_num)
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left dRay (by unfold CD; norm_num))
        (mul_le_mul_of_nonneg_left pRay (by unfold CP; norm_num)))
        (mul_le_mul_of_nonneg_left i1Ray (by norm_num)))
        (mul_le_mul_of_nonneg_left i2Ray (by norm_num))
    _ ≤ _ := by unfold C CD CP; norm_num

set_option maxHeartbeats 650000 in
/-- Pay every actual empty-middle box on the whole ray. The box
footprint may be taken at a shift independent of the coefficients. -/
theorem empty_on_ray {n A B s t : ℕ} {terminal : ℕ → ℤ} {V : ℝ}
    (theta : Theta4) (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n t 0.4444 terminal) (li : ∀ x∈T,0 < x.1) :
    (∑ x∈T, |piece n A B s terminal x|) ≤ 0.000025*((halfRadius (B-A):ℝ)*V) := by
  let h := height2 n
  let r := (halfRadius (B-A):ℝ)
  let X := reference n
  let Nrm := 2*uniformWeight*sqrt (primeCost n)
  let Bnd := diagonalBudget h+positiveBudget h+PositiveNarrowInverse.inverseBudget h
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
  have xp : 0 < X := by unfold X; positivity
  have r0 := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).le.trans radius
  have L := PositiveNarrowOccupied.reference_log height
  have hL : 846 ≤ logReference n :=
    (show (846:ℝ)≤(PositiveNarrowVector.anchorLowerLog:ℝ) by norm_num [PositiveNarrowVector.anchorLowerLog]).trans L
  have L0 : 0 < logReference n := (by norm_num : (0:ℝ)<846).trans_le hL
  have V0 : 0 ≤ V := by
    have p := (show (0:ℝ)<0.56 by norm_num).trans_le volume
    exact (pos_of_mul_pos_left p (by positivity)).le
  have vol : (1:ℝ) ≤ V*((31/250:ℝ)/0.56*logReference n) := by linarith only [volume]
  have N0 : 0 ≤ Nrm := by unfold Nrm uniformWeight; positivity
  have geom (x : Cell) (hx : x∈T) : (x.1:ℝ)≤0.4444*h ∧ (x.2:ℝ)≤0.1584*h ∧
      (x.1:ℝ)+x.2≤0.55*h := by
    have g := OccupiedBoxGeometry.box_bounds_at (by linarith only [hL] : 1 ≤ logReference n)
      (by norm_num : (0.4444:ℝ)≤0.467) choices (covered hx)
    simpa only [h,show (3*(0.55-0.4444)/2:ℝ)=0.1584 by norm_num] using g
  have valid (x : Cell) (hx : x∈T) := (geom x hx).2
  have caps (x : Cell) (hx : x∈T) :
      let k := ⌊0.1584*h-(x.2:ℝ)⌋₊
      rho n terminal x ≤ if k<42 then (density k:ℝ) else 1 := by
    intro k
    by_cases near : k<42
    · rw [ite_eq_left near]
      have bin : (k:ℝ) ≤ PositiveNarrowRay.shortLoss h x.2 :=
        Nat.floor_le (sub_nonneg.mpr (valid x hx).1)
      have bin' : PositiveNarrowRay.shortLoss h x.2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
      exact (div_le_iff₀ (by positivity)).mpr
        (PositiveNarrowOccupied.actual_short_density theta height near bin bin' large choices)
    · rw [ite_eq_right near]
      exact rho_le_one large
  have Xread : X=dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have diag := diagonal_sum h0 radius T (fun x hx => (valid x hx).2) (fun x hx => (geom x hx).1)
  have pos := positive_sum radius T (rho n terminal) (fun x _ => rho_nonneg n terminal x) valid caps
  have inv := PositiveNarrowInverse.sum_closed T height radius (fun x _ => rho_nonneg n terminal x)
    (fun x _ => rho_le_one large) valid
  have moment : (∑ x∈T,boxPrice (2^x.1) (2^x.2) X r (rho n terminal x)) ≤ r*Bnd := by
    unfold boxPrice
    rw [Xread,←mul_sum]
    apply mul_le_mul_of_nonneg_left _ r0
    simp only [sum_add_distrib]
    exact add_le_add (add_le_add diag pos) inv
  have core : (∑ x∈T, |piece n A B s terminal x|) ≤ Nrm*(r*Bnd) := by
    calc
      _ ≤ ∑ x∈T,Nrm*boxPrice (2^x.1) (2^x.2) X r (rho n terminal x) :=
        sum_le_sum fun x hx => EmptyMiddleTensor1230.piece_bound theta hL large (li x hx)
          hn ha hab hb wide choices (covered hx)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left moment N0
  have core0 : 0 ≤ Nrm*(r*Bnd) := (sum_nonneg fun _ _ => abs_nonneg _).trans core
  calc
    _ ≤ Nrm*(r*Bnd) := core
    _ ≤ (Nrm*(r*Bnd))*(V*((31/250:ℝ)/0.56*logReference n)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left vol core0
    _ = ((31/250:ℝ)/0.56*logReference n*Nrm*Bnd)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (normalized_budget height) (mul_nonneg r0 V0)

#print axioms positive_sum
#print axioms diagonal_sum
#print axioms normalized_budget
#print axioms empty_on_ray

end
end OppermannP2.EmptyMiddleRay1230
