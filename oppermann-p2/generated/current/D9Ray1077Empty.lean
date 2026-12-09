import D9Ray1077EmptyTensor
import EmptyMiddlePositive1077
import D9Ray1077Chart

/-! The low marked empty-middle column needs no new inverse moments.
After projection, a crude count of the dyadic boxes already pays the
diagonal and the two inverse terms. Only the positive term needs the
two compulsory short primes. -/

namespace OppermannP2.D9Ray1077Empty

open Finset Real LegendreP2 LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open D9Ray1077Assembly (witnessedLow radiusVolume identityLow identity_low_split headLow markBoundary otherBoxes)
open D9Ray1230Assembly (Chart ChartSpec admissibleTerminal mainBoxes main_boxes_covered sumMean nonemptyCuts)
open D9Ray1077EmptyTensor (columnsLow pieceLow long_le log_floor)
open TailHeight (height2 height2_log)
open TentTailCount (reference logReference cutoff)
open ShiftedExceptional1230 (boundary)
open ShiftedTailTransport (tailRowsAt foldGroupOn)
open ScoreSievePhysicalPackets (columnWord)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half)
open ShiftedIdentityTensor (boxPrice diagonalPrice positivePrice)
open ShiftedIdentityMoments (diagonalFactor diagonalMoment positiveFactor)
open PositiveNarrowTransport (rho rho_nonneg rho_le_one)
open EmptyMiddleTensor1230 (uniformWeight primeCost)
open private dyad_pos dyad_order dyad_add dyad_rpow G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private radius_D radius_P from ShiftedIdentityScalar
open private axis_scaling half_coefficient_le threeQuarters_coefficient_le from ImprovedInverseMoments
open private abs_mean_le from ShiftedFoldPaid
open scoped Classical

noncomputable section

private def shadow (h : ℝ) : ℝ :=
  14*(h/1077)*dyad (-0.05*h)+30*dyad (-0.0479*h)+128*dyad (-0.075*h)

private def budget (h : ℝ) : ℝ :=
  let y := h/1077
  1120000*y^3*dyad (-0.05*h)+19.173*dyad (-0.0208*h)+
    2400000*y^2*dyad (-0.0479*h)+10240000*y^2*dyad (-0.075*h)

private theorem card_bound {h : ℝ} (height : 1077 ≤ h) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4*h) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*h) :
    (T.card:ℝ) ≤ 80000*(h/1077)^2 := by
  let P := range (⌊0.4*h⌋₊+1)
  let Q := range (⌊0.1584*h⌋₊+1)
  let y := h/1077
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1077).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have eq : h=1077*y := by unfold y; ring
  have inside : T ⊆ P ×ˢ Q := by
    intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (long x hx))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (short x hx)))⟩
  have count := card_le_card inside
  rw [card_product] at count
  have cast : (T.card:ℝ) ≤ ((⌊0.4*h⌋₊:ℝ)+1)*((⌊0.1584*h⌋₊:ℝ)+1) := by
    exact_mod_cast (show T.card ≤ (⌊0.4*h⌋₊+1)*(⌊0.1584*h⌋₊+1) by simpa only [P,Q,card_range] using count)
  have a : (0.4:ℝ)*h+1 ≤ (0.4*1077+1)*y := by linarith only [eq,y1]
  have b : (0.1584:ℝ)*h+1 ≤ (0.1584*1077+1)*y := by linarith only [eq,y1]
  calc
    _ ≤ (0.4*h+1)*(0.1584*h+1) := by
      exact cast.trans (mul_le_mul (add_le_add_left (Nat.floor_le (show 0 ≤ (0.4:ℝ)*h by positivity)) 1)
        (add_le_add_left (Nat.floor_le (show 0 ≤ (0.1584:ℝ)*h by positivity)) 1) (by positivity) (by positivity))
    _ ≤ ((0.4*1077+1)*y)*((0.1584*1077+1)*y) := by gcongr
    _ ≤ _ := by
      change ((0.4*1077+1)*y)*((0.1584*1077+1)*y) ≤ 80000*y^2
      nlinarith only [sq_nonneg y]

private theorem shadow_bound {h r density : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (density0 : 0 ≤ density) (unit : density ≤ 1)
    (k : Cell) (long : (k.1:ℝ) ≤ 0.4*h) (short : (k.2:ℝ) ≤ 0.1584*h)
    (area : (k.1:ℝ)+k.2 ≤ 0.55*h) :
    diagonalPrice (2^k.1) (2^k.2) r+
      ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r density ≤ shadow h := by
  let y := h/1077
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1077).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have eq : h=1077*y := by unfold y; ring
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le rad
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have log1 : log (2:ℝ) ≤ 0.69315 := by linarith only [Real.log_two_lt_d9]
  have root : sqrt (8+log 2*(k.2:ℝ)) ≤ 12*y := by
    apply sqrt_le_iff.mpr
    have line := mul_le_mul_of_nonneg_left short log0
    have line' := mul_le_mul_of_nonneg_right log1 (show 0 ≤ (0.1584:ℝ)*h by positivity)
    have y2 : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
    exact ⟨by positivity,by nlinarith only [line.trans line',eq,y1,y2]⟩
  have clip0 : 0 ≤ HeadTailDiagonal.clip (3/2) (11/5) r k := by
    unfold HeadTailDiagonal.clip
    exact le_min zero_le_one (by positivity [dyad_pos ((k.1:ℝ)+k.2)])
  have clip1 : HeadTailDiagonal.clip (3/2) (11/5) r k ≤ 1 := min_le_left _ _
  have moment0 : 0 ≤ dyad ((1/2:ℝ)*k.1)*HeadTailDiagonal.clip (3/2) (11/5) r k*sqrt (8+log 2*k.2) :=
    mul_nonneg (mul_nonneg (dyad_pos _).le clip0) (sqrt_nonneg _)
  have longPower : dyad ((1/2:ℝ)*k.1) ≤ dyad (0.2*h) := dyad_order (by linarith only [long])
  have diag : diagonalPrice (2^k.1) (2^k.2) r ≤ 14*y*dyad (-0.05*h) := by
    refine (ShiftedIdentityMoments.diagonal_le k (by norm_num) rad).trans ?_
    unfold diagonalFactor diagonalMoment
    calc
      _ ≤ (6.27/8)*1.4215*dyad (-h/4)*(dyad (0.2*h)*1*(12*y)) := by
        have d0 := (dyad_pos (-h/4)).le
        have d1 := (dyad_pos (0.2*h)).le
        gcongr <;> exact radius_D
      _ = ((6.27/8)*1.4215*12)*y*dyad (-0.05*h) := by
        rw [show -0.05*h=-h/4+0.2*h by ring,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) y0) (dyad_pos _).le
  have radSqrt : (0.4949:ℝ)*sqrt (dyad h) ≤ r := by
    rw [sqrt_eq_rpow,dyad_rpow,show h*(1/2:ℝ)=h/2 by ring]
    exact rad
  have raw := ImprovedIdentityInverse.normalized_price_le (2^k.1) (2^k.2)
    (by positivity) (by positivity) (dyad_pos _) (by norm_num) density0 radSqrt
  have axisOne := axis_scaling k (a:=3/4) (b:=1) (c:=1/2) (h:=h)
  have axisTwo := axis_scaling k (a:=1) (b:=1) (c:=5/8) (h:=h)
  simp only [rpow_one,one_mul] at axisOne axisTwo
  let C : ℝ := 2*sqrt 2*6.27/(0.4949:ℝ)^(1/2:ℝ)
  let D : ℝ := 4*15.2/(0.4949:ℝ)^(3/4:ℝ)
  have read : ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r density ≤
      C*density*dyad ((3/4:ℝ)*k.1+k.2-h/2)+D*density*dyad ((k.1:ℝ)+k.2-(5/8:ℝ)*h) := by
    refine raw.trans_eq ?_
    unfold C D
    rw [show h/2=(1/2:ℝ)*h by ring,←axisOne,←axisTwo]
    ring
  have inv₁ : dyad ((3/4:ℝ)*k.1+k.2-h/2) ≤ dyad (-0.0479*h) := dyad_order (by linarith only [area,short])
  have inv₂ : dyad ((k.1:ℝ)+k.2-(5/8:ℝ)*h) ≤ dyad (-0.075*h) := dyad_order (by linarith only [area])
  have c0 : 0 ≤ C := by unfold C; positivity
  have d0 : 0 ≤ D := by unfold D; positivity
  have inv : C*density*dyad ((3/4:ℝ)*k.1+k.2-h/2)+D*density*dyad ((k.1:ℝ)+k.2-(5/8:ℝ)*h) ≤
      30*dyad (-0.0479*h)+128*dyad (-0.075*h) := by
    have boundC : C ≤ 30 := half_coefficient_le
    have boundD : D ≤ 128 := threeQuarters_coefficient_le
    calc
      _ ≤ 30*1*dyad (-0.0479*h)+128*1*dyad (-0.075*h) := by
        gcongr <;> exact (dyad_pos _).le
      _ = _ := by ring
  exact (add_le_add diag (read.trans inv)).trans_eq (by unfold shadow y; ring)

set_option maxHeartbeats 500000 in
private theorem spatial_sum {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (theta : Theta4)
    (xp : 0 < reference n) (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4*height2 n)
    (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*height2 n ∧ (x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,boxPrice (2^x.1) (2^x.2) (reference n) r (rho n terminal x)) ≤
      r*budget (height2 n) := by
  let h := height2 n
  let y := h/1077
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have squares : reference n=dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have sh := sum_le_sum (fun x (hx : x∈T) => shadow_bound height rad
    (rho_nonneg n terminal x) (rho_le_one large) x (long x hx) (valid x hx).1 (valid x hx).2)
  have B0 : 0 ≤ shadow h := by unfold shadow; positivity [dyad_pos (-0.05*h),dyad_pos (-0.0479*h),dyad_pos (-0.075*h)]
  have shBound : (∑ x∈T,(diagonalPrice (2^x.1) (2^x.2) r+
      ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (rho n terminal x))) ≤
      (80000*y^2)*shadow h := by
    simpa only [sum_const,nsmul_eq_mul] using sh.trans
      (show (∑ _x∈T,shadow h) ≤ (80000*y^2)*shadow h by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_bound height T long (fun x hx => (valid x hx).1)) B0)
  have pp := EmptyMiddlePositive1077.actual_positive_sum theta height large choices rad T valid
  have P : (∑ x∈T,positivePrice (2^x.1) (2^x.2) (dyad h) r (rho n terminal x)) ≤
      19.173*dyad (-0.0208*h) := by
    refine pp.trans ?_
    have s2 : sqrt (2:ℝ) ≤ 1.414214 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    change positiveFactor 0.4949 h*(dyad (0.3542*h)*G (1/2)*0.067) ≤ _
    unfold positiveFactor
    calc
      _ ≤ 24.6*1.414214*2.40910*dyad (-3*h/8)*(dyad (0.3542*h)*3.41422*0.067) := by
        have e0 := (dyad_pos (-3*h/8)).le
        have f0 := (dyad_pos (0.3542*h)).le
        have g0 := (G_pos (s:=1/2) (by norm_num)).le
        gcongr <;> first | exact radius_P | exact G_half
      _ = (24.6*1.414214*2.40910*3.41422*0.067)*dyad (-0.0208*h) := by
        rw [show -0.0208*h=-3*h/8+0.3542*h by ring,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le
  have B : 80000*y^2*shadow h+19.173*dyad (-0.0208*h)=budget h := by
    unfold shadow budget y
    ring
  rw [squares]
  simp only [boxPrice,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [←B]
  simp only [sum_add_distrib] at shBound ⊢
  linarith only [shBound,P]

private theorem shifted_decay {h : ℝ} (height : 1077 ≤ h) (p : ℕ) {rate cap : ℝ}
    (slope : (p:ℝ)/1077+log 2*rate ≤ 0) (bound : dyad (rate*1077) ≤ cap) :
    (h/1077)^p*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1077) height p slope).trans bound

private theorem normalized_budget {n : ℕ} (height : 1077 ≤ height2 n) :
    (31/250:ℝ)/0.56*logReference n*(2*uniformWeight*sqrt (primeCost n))*budget (height2 n) ≤ 0.000125 := by
  let h := height2 n
  let y := h/1077
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1077).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have B0 : 0 ≤ budget h := by
    unfold budget
    positivity [dyad_pos (-0.05*h),dyad_pos (-0.0208*h),dyad_pos (-0.0479*h),dyad_pos (-0.075*h)]
  have Lpos : 0 < logReference n := (by norm_num : (0:ℝ)<746.5).trans_le (log_floor height)
  have Lcap : logReference n ≤ 746.6*y := by
    rw [←height2_log]
    have logCap := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold h y at *
    linarith only [logCap,h0]
  have normCap : 2*uniformWeight*sqrt (primeCost n) ≤ 0.21751 := by
    let w : ℝ := 0.21751/(2*uniformWeight)
    have w0 : 0 ≤ w := by norm_num [w,uniformWeight]
    have c : primeCost n ≤ w^2 := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.004)
      (by norm_num : (0:ℝ)<(31/250)*746.5)
      (mul_le_mul_of_nonneg_left (log_floor height) (by norm_num : (0:ℝ)≤31/250))).trans
        (by norm_num [w,uniformWeight])
    calc
      _ ≤ 2*uniformWeight*w := mul_le_mul_of_nonneg_left ((sqrt_le_sqrt c).trans_eq (sqrt_sq w0))
        (by norm_num [uniformWeight])
      _ = _ := by norm_num [w,uniformWeight]
  have norm0 : 0 ≤ 2*uniformWeight*sqrt (primeCost n) := by unfold uniformWeight; positivity
  have d : y^4*dyad (-0.05*h) ≤ 6.2e-17 := shifted_decay height 4 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-53.85) 6.2e-17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p : y^1*dyad (-0.0208*h) ≤ 1.81e-7 := shifted_decay height 1 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-22.4016) 1.81e-7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have i : y^3*dyad (-0.0479*h) ≤ 3e-16 := shifted_decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-51.5883) 3e-16 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have j : y^3*dyad (-0.075*h) ≤ 5e-25 := shifted_decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-80.775) 5e-25 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  let C : ℝ := (31/250)/0.56*746.6*0.21751
  calc
    _ ≤ (31/250:ℝ)/0.56*(746.6*y)*0.21751*budget h := by gcongr
    _ = C*(1120000*(y^4*dyad (-0.05*h))+19.173*(y^1*dyad (-0.0208*h))+
        2400000*(y^3*dyad (-0.0479*h))+10240000*(y^3*dyad (-0.075*h))) := by
      unfold C budget y
      ring
    _ ≤ C*(1120000*6.2e-17+19.173*1.81e-7+2400000*3e-16+10240000*5e-25) := by gcongr
    _ ≤ _ := by norm_num [C]

theorem folded_empty_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {chart : Chart n}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) (read : ChartSpec n terminal chart) :
    |sumMean n (mainBoxes n terminal) (fun k s =>
      foldGroupOn n A B s boundary terminal (chart k s) 1 (tailRowsAt n boundary terminal k)
        ((witnessedLow n terminal k).filter fun c => columnWord n c = []))| ≤
      0.000125*radiusVolume n A B := by
  let T := mainBoxes n terminal
  let S := T.filter fun k => (columnsLow n terminal k).Nonempty
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let Nrm := 2*uniformWeight*sqrt (primeCost n)
  let Bnd := budget (height2 n)
  have logLow : 746.5 ≤ L := log_floor height
  have lp : 0 < L := (by norm_num : (0:ℝ)<746.5).trans_le logLow
  have r0 : 0 ≤ r := by unfold r; positivity
  have n0 : 0 ≤ Nrm := by unfold Nrm uniformWeight; positivity
  have wt : 0 < shiftWidth L := by simp [shiftWidth]
  apply abs_mean_le wt
  intro s _ t _
  simp_rw [D9Ray1077EmptyTensor.folded_eq large chart read]
  have sub : S ⊆ T := filter_subset _ _
  have allowed : S ⊆ OccupiedSupport.boxesAt n 0 boundary terminal := sub.trans main_boxes_covered
  have geom (k : Cell) (hk : k∈S) : (k.2:ℝ) ≤ 0.1584*height2 n ∧ (k.1:ℝ)+k.2 ≤ 0.55*height2 n := by
    have all := OccupiedBoxGeometry.box_bounds_at (by linarith only [logLow] : 1 ≤ logReference n)
      (by norm_num [boundary] : boundary ≤ 0.467) choices (allowed hk)
    simpa only [boundary,show (3*(0.55-0.4444)/2:ℝ)=0.1584 by norm_num] using all.2
  have long (k : Cell) (hk : k∈S) := long_le large (mem_filter.mp hk).2
  have lip (k : Cell) (hk : k∈S) : 0 < k.1 := by
    have side := (mem_filter.mp (mem_filter.mp (sub hk)).1).2.1
    exact_mod_cast (show (0:ℝ) < k.1 by linarith only [side,height])
  have cover : (∑ k∈S,pieceLow n A B (s+t) terminal k) = ∑ k∈T,pieceLow n A B (s+t) terminal k := by
    apply sum_subset sub
    intro k hk off
    have empty : columnsLow n terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun present => off (mem_filter.mpr ⟨hk,present⟩))
    simp [pieceLow,empty]
  rw [←cover]
  have paid (k : Cell) (hk : k∈S) := D9Ray1077EmptyTensor.piece_bound (s:=s+t) theta
    (show 746 ≤ logReference n by linarith only [logLow]) large (lip k hk)
    hn ha hab hb wide choices (allowed hk)
  have price := spatial_sum theta (by positivity) height large choices rad S long geom
  have normalized := normalized_budget height
  have reduce : Nrm*Bnd ≤ 0.000125*(0.56/((31/250:ℝ)*L)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (31/250:ℝ)*L)).mpr
    calc
      _ = ((31/250:ℝ)/0.56*L*Nrm*Bnd)*0.56 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right normalized (by norm_num)
  calc
    _ ≤ ∑ k∈S,|pieceLow n A B (s+t) terminal k| := abs_sum_le_sum_abs _ _
    _ ≤ Nrm*(∑ k∈S,boxPrice (2^k.1) (2^k.2) (reference n) r (rho n terminal k)) := by
      rw [mul_sum]
      exact sum_le_sum paid
    _ ≤ Nrm*(r*Bnd) := mul_le_mul_of_nonneg_left price n0
    _ = r*(Nrm*Bnd) := by ring
    _ ≤ r*(0.000125*(0.56/((31/250:ℝ)*L))) := mul_le_mul_of_nonneg_left reduce r0
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume (by norm_num)) r0).trans_eq
      (by unfold r radiusVolume; ring)

#print axioms folded_empty_on_ray

def nonemptyLow (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (chart : Chart n) : ℝ :=
  foldGroupOn n A B s boundary terminal (chart k s) 1 (tailRowsAt n boundary terminal k)
    ((witnessedLow n terminal k).filter fun c => columnWord n c ≠ [])

structure RemainingPrices (n A B : ℕ) (terminal : ℕ → ℤ) (chart : Chart n) : Prop where
  pure : |triangularMean (shiftWidth (logReference n))
      (fun s => PureMarkSupport1230.highContribution n A B s markBoundary terminal)| ≤
    0.000073*radiusVolume n A B
  other : |sumMean n (otherBoxes n terminal)
      (fun k s => MarkedBoundarySplit.lowBox n A B s boundary markBoundary terminal k)| ≤
    0.000000000001*radiusVolume n A B
  head : |sumMean n (mainBoxes n terminal) (fun k s => headLow n A B s terminal k)| ≤
    0.000239*radiusVolume n A B
  nonempty : |sumMean n (mainBoxes n terminal) (fun k s => nonemptyLow n A B s terminal k chart)| ≤
    0.00596*radiusVolume n A B

/-- The empty-middle contribution is paid here, alongside the already
paid nonidentity part in the count assembly. -/
theorem rough_count_from_remaining_prices {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1077 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (prices : 2 ≤ B-A → 3 ≤ cutoff n → 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ) →
      0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n) →
      ∀ terminal, admissibleTerminal n terminal → ∀ chart : Chart n, ChartSpec n terminal chart →
        (∀ k s, PivotRectangleSupport.RetainsTests n s boundary terminal k (nonemptyCuts (chart k s))) →
        RemainingPrices n A B terminal chart) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  apply D9Ray1077Assembly.rough_count_from_prices theta hn ha hab hb height length
  intro wide large rad volume terminal choices
  have logLower := log_floor height
  have enough : 124 ≤ logReference n := by linarith only [logLower]
  obtain ⟨chart,read,retained⟩ := D9Ray1077Chart.exists_chart_with_tests theta enough large choices
  have pay := prices wide large rad volume terminal choices chart read retained
  have empty := folded_empty_on_ray theta hn ha hab.le hb wide height large rad volume choices read
  let K := mainBoxes n terminal
  let missed (k : Cell) (s : ℕ) :=
    foldGroupOn n A B s boundary terminal (chart k s) 1 (tailRowsAt n boundary terminal k)
      ((witnessedLow n terminal k).filter fun c => columnWord n c = [])
  have split : sumMean n K (fun k s => identityLow n A B s terminal k chart) =
      sumMean n K missed + sumMean n K (fun k s => nonemptyLow n A B s terminal k chart) := by
    unfold sumMean nonemptyLow
    simp_rw [identity_low_split, sum_add_distrib, mean_add]
    rfl
  refine ⟨chart,read,pay.pure,pay.other,pay.head,?_⟩
  change |sumMean n K (fun k s => identityLow n A B s terminal k chart)| ≤ _
  rw [split]
  exact (abs_add_le _ _).trans ((add_le_add empty pay.nonempty).trans_eq (by ring))

#print axioms rough_count_from_remaining_prices

end
end OppermannP2.D9Ray1077Empty
