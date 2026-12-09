import EmptyMiddleSupport988

/-! The same two-prime short density pays the common physical split;
the actual long prime provides the extra taper for large long axes. -/
namespace OppermannP2.D9Ray988Empty

open Finset hiding shadow
open Real LegendreP2 LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open D9Ray1077Assembly (radiusVolume)
open D9SplitChart (witnessedLow ChartSpec mainBoxes main_boxes_covered)
open D9Ray1230Assembly (Chart admissibleTerminal sumMean)
open TailHeight (height2 height2_log)
open TentTailCount (reference logReference cutoff)
open ShiftedTailTransport (tailRowsAt foldGroupOn)
open ScoreSievePhysicalPackets (columnWord)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half)
open ShiftedIdentityTensor (boxPrice diagonalPrice positivePrice)
open ShiftedIdentityMoments (diagonalFactor diagonalMoment positiveFactor)
open EmptyMiddleSplitTensor (columnsLow pieceLow long_le rho rho_nonneg rho_le_one)
open EmptyMiddleSupport988 (actual_positive_sum_with_area)
open private dyad_pos dyad_order dyad_add dyad_rpow G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private radius_D radius_P from ShiftedIdentityScalar
open private axis_scaling half_coefficient_le threeQuarters_coefficient_le from ImprovedInverseMoments
open private abs_mean_le from ShiftedFoldPaid
open scoped Classical

local notation "b₀" => (0.442:ℝ)

noncomputable section

private def shadow (h : ℝ) : ℝ :=
  14*(h/988)*dyad (-0.05*h)+30*dyad (-0.047*h)+128*dyad (-0.075*h)

private def budget (h rate : ℝ) : ℝ :=
  let y := h/988
  1120000*y^3*dyad (-0.05*h)+21.47*dyad (rate*h)+
    2400000*y^2*dyad (-0.047*h)+10240000*y^2*dyad (-0.075*h)

private theorem card_bound {h : ℝ} (height : 988 ≤ h) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4*h) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.162*h) :
    (T.card:ℝ) ≤ 80000*(h/988)^2 := by
  let P := range (⌊0.4*h⌋₊+1)
  let Q := range (⌊0.162*h⌋₊+1)
  let y := h/988
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 988).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<988)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have eq : h=988*y := by unfold y; ring
  have inside : T ⊆ P ×ˢ Q := by
    intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (long x hx))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (short x hx)))⟩
  have count := card_le_card inside
  rw [card_product] at count
  have cast : (T.card:ℝ) ≤ ((⌊0.4*h⌋₊:ℝ)+1)*((⌊0.162*h⌋₊:ℝ)+1) := by
    exact_mod_cast (show T.card ≤ (⌊0.4*h⌋₊+1)*(⌊0.162*h⌋₊+1) by simpa only [P,Q,card_range] using count)
  have a : (0.4:ℝ)*h+1 ≤ (0.4*988+1)*y := by linarith only [eq,y1]
  have b : (0.162:ℝ)*h+1 ≤ (0.162*988+1)*y := by linarith only [eq,y1]
  calc
    _ ≤ (0.4*h+1)*(0.162*h+1) := by
      exact cast.trans (mul_le_mul (add_le_add_left (Nat.floor_le (show 0 ≤ (0.4:ℝ)*h by positivity)) 1)
        (add_le_add_left (Nat.floor_le (show 0 ≤ (0.162:ℝ)*h by positivity)) 1) (by positivity) (by positivity))
    _ ≤ ((0.4*988+1)*y)*((0.162*988+1)*y) := by gcongr
    _ ≤ _ := by
      change ((0.4*988+1)*y)*((0.162*988+1)*y) ≤ 80000*y^2
      nlinarith only [sq_nonneg y]

private theorem shadow_bound {h r density : ℝ} (height : 988 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (density0 : 0 ≤ density) (unit : density ≤ 1)
    (k : Cell) (long : (k.1:ℝ) ≤ 0.4*h) (short : (k.2:ℝ) ≤ 0.162*h)
    (area : (k.1:ℝ)+k.2 ≤ 0.55*h) :
    diagonalPrice (2^k.1) (2^k.2) r+
      ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r density ≤ shadow h := by
  let y := h/988
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 988).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<988)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have eq : h=988*y := by unfold y; ring
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le rad
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have log1 : log (2:ℝ) ≤ 0.69315 := by linarith only [Real.log_two_lt_d9]
  have root : sqrt (8+log 2*(k.2:ℝ)) ≤ 12*y := by
    apply sqrt_le_iff.mpr
    have line := mul_le_mul_of_nonneg_left short log0
    have line' := mul_le_mul_of_nonneg_right log1 (show 0 ≤ (0.162:ℝ)*h by positivity)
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
  have inv₁ : dyad ((3/4:ℝ)*k.1+k.2-h/2) ≤ dyad (-0.047*h) := dyad_order (by linarith only [area,short])
  have inv₂ : dyad ((k.1:ℝ)+k.2-(5/8:ℝ)*h) ≤ dyad (-0.075*h) := dyad_order (by linarith only [area])
  have c0 : 0 ≤ C := by unfold C; positivity
  have d0 : 0 ≤ D := by unfold D; positivity
  have inv : C*density*dyad ((3/4:ℝ)*k.1+k.2-h/2)+D*density*dyad ((k.1:ℝ)+k.2-(5/8:ℝ)*h) ≤
      30*dyad (-0.047*h)+128*dyad (-0.075*h) := by
    have boundC : C ≤ 30 := half_coefficient_le
    have boundD : D ≤ 128 := threeQuarters_coefficient_le
    calc
      _ ≤ 30*1*dyad (-0.047*h)+128*1*dyad (-0.075*h) := by
        gcongr <;> exact (dyad_pos _).le
      _ = _ := by ring
  exact (add_le_add diag (read.trans inv)).trans_eq (by unfold shadow y; ring)

set_option maxHeartbeats 500000 in
private theorem spatial_sum {n : ℕ} {terminal : ℕ → ℤ} {r top : ℝ} (theta : Theta4)
    (xp : 0 < reference n) (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4*height2 n)
    (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.162*height2 n ∧ (x.1:ℝ)+x.2 ≤ 0.55*height2 n ∧ (x.1:ℝ)+x.2 ≤ top*height2 n) :
    (∑ x∈T,boxPrice (2^x.1) (2^x.2) (reference n) r (rho n b₀ terminal x)) ≤
      r*budget (height2 n) ((top+0.162)/2-0.375) := by
  let h := height2 n
  let y := h/988
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have squares : reference n=dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have sh := sum_le_sum (fun x (hx : x∈T) => shadow_bound height rad
    (rho_nonneg n b₀ terminal x) (rho_le_one large) x (long x hx) (valid x hx).1 (valid x hx).2.1)
  have B0 : 0 ≤ shadow h := by unfold shadow; positivity [dyad_pos (-0.05*h),dyad_pos (-0.047*h),dyad_pos (-0.075*h)]
  have shBound : (∑ x∈T,(diagonalPrice (2^x.1) (2^x.2) r+
      ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r (rho n b₀ terminal x))) ≤
      (80000*y^2)*shadow h := by
    simpa only [sum_const,nsmul_eq_mul] using sh.trans
      (show (∑ _x∈T,shadow h) ≤ (80000*y^2)*shadow h by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_bound height T long (fun x hx => (valid x hx).1)) B0)
  have pp := actual_positive_sum_with_area theta height large choices rad T
    (fun x hx => ⟨(valid x hx).1,(valid x hx).2.2⟩)
  let power := (top*h+0.162*h)/2
  let rate := (top+0.162)/2-0.375
  have P : (∑ x∈T,positivePrice (2^x.1) (2^x.2) (dyad h) r (rho n b₀ terminal x)) ≤
      21.47*dyad (rate*h) := by
    refine pp.trans ?_
    have s2 : sqrt (2:ℝ) ≤ 1.414214 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    change positiveFactor 0.4949 h*(dyad (power)*G (1/2)*0.075) ≤ _
    unfold positiveFactor
    calc
      _ ≤ 24.6*1.414214*2.40910*dyad (-3*h/8)*(dyad (power)*3.41422*0.075) := by
        have e0 := (dyad_pos (-3*h/8)).le
        have f0 := (dyad_pos (power)).le
        have g0 := (G_pos (s:=1/2) (by norm_num)).le
        gcongr <;> first | exact radius_P | exact G_half
      _ = (24.6*1.414214*2.40910*3.41422*0.075)*dyad (rate*h) := by
        rw [show rate*h=-3*h/8+power by unfold rate power; ring,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le
  have B : 80000*y^2*shadow h+21.47*dyad (rate*h)=budget h rate := by
    unfold shadow budget y
    ring
  rw [squares]
  simp only [boxPrice,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [←B]
  simp only [sum_add_distrib] at shBound ⊢
  linarith only [shBound,P]

private theorem shifted_decay {h : ℝ} (height : 988 ≤ h) (p : ℕ) {rate cap : ℝ}
    (slope : (p:ℝ)/988+log 2*rate ≤ 0) (bound : dyad (rate*988) ≤ cap) :
    (h/988)^p*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<988) height p slope).trans bound


private theorem log_floor {n : ℕ} (height : 988 ≤ height2 n) : 684.8 ≤ logReference n := by
  rw [←height2_log]
  have lower := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [lower,log_two_gt_d9]

private def primeNorm (tag L : ℝ) : ℝ :=
  2*(1-(263/125:ℝ)*tag)*sqrt (2.004/(tag*L))

private theorem prime_norm_nonneg {tag L : ℝ} (small : tag < 125/263) :
    0 ≤ primeNorm tag L := by
  unfold primeNorm
  exact mul_nonneg (by linarith only [small]) (sqrt_nonneg _)

private theorem prime_norm_le {tag L K : ℝ} (hL : 684.8 ≤ L)
    (tag0 : 0 < tag) (tagSmall : tag < 125/263) (K0 : 0 ≤ K)
    (estimate : 2.004/(tag*684.8) ≤ (K/(2*(1-(263/125:ℝ)*tag)))^2) :
    primeNorm tag L ≤ K := by
  have w : 0 < 2*(1-(263/125:ℝ)*tag) := by linarith only [tagSmall]
  have s : sqrt (2.004/(tag*L)) ≤ K/(2*(1-(263/125:ℝ)*tag)) := by
    apply (sqrt_le_iff).mpr
    exact ⟨div_nonneg K0 w.le, (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos tag0 (by norm_num))
      (mul_le_mul_of_nonneg_left hL tag0.le)).trans estimate⟩
  unfold primeNorm
  exact (mul_le_mul_of_nonneg_left s w.le).trans_eq
    (by rw [←mul_div_assoc,mul_div_cancel_left₀ _ w.ne'])

private theorem normalized {n : ℕ} (height : 988 ≤ height2 n) {N M rate pole c : ℝ}
    (N0 : 0 ≤ N) (Ncap : N ≤ M) (slope : 1/988+log 2*rate ≤ 0)
    (first : dyad (rate*988) ≤ pole)
    (atAnchor : (31/250:ℝ)/0.56*684.83*M*
      (1120000*1.347e-15+21.47*pole+2400000*1.051e-14+10240000*4.94e-23) ≤ c) :
    (31/250:ℝ)/0.56*logReference n*N*budget (height2 n) rate ≤ c := by
  let h := height2 n
  let y := h/988
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤988).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have B0 : 0 ≤ budget h rate := by
    unfold budget
    positivity [dyad_pos (-0.05*h),dyad_pos (rate*h),dyad_pos (-0.047*h),dyad_pos (-0.075*h)]
  have Lcap : logReference n ≤ 684.83*y := by
    rw [←height2_log]
    have logCap := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold h y at *
    linarith only [logCap,h0]
  have d : y^4*dyad (-0.05*h) ≤ 1.347e-15 := shifted_decay height 4 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-49.4) 1.347e-15 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p : y^1*dyad (rate*h) ≤ pole := shifted_decay height 1 (by simpa only [Nat.cast_one] using slope) first
  have i : y^3*dyad (-0.047*h) ≤ 1.051e-14 := shifted_decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-46.436) 1.051e-14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have j : y^3*dyad (-0.075*h) ≤ 4.94e-23 := shifted_decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-74.1) 4.94e-23 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  let C : ℝ := (31/250)/0.56*684.83*M
  calc
    _ ≤ (31/250:ℝ)/0.56*(684.83*y)*M*budget h rate := by gcongr
    _ = C*(1120000*(y^4*dyad (-0.05*h))+21.47*(y^1*dyad (rate*h))+
        2400000*(y^3*dyad (-0.047*h))+10240000*(y^3*dyad (-0.075*h))) := by
      unfold budget C y
      ring
    _ ≤ C*(1120000*1.347e-15+21.47*pole+2400000*1.051e-14+10240000*4.94e-23) := by
      have c0 : 0 ≤ C := by unfold C; positivity [N0.trans Ncap]
      gcongr
    _ ≤ _ := atAnchor


/-- Use the lower endpoint of each long prime in the complete
empty-column norm. A single physical split pays the low-long part by
its area gap, and the high-long part by its smaller marked weight. -/
theorem folded_empty_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {chart : Chart n}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) (read : ChartSpec n b₀ terminal chart) :
    |sumMean n (mainBoxes n b₀ terminal) (fun k s =>
      foldGroupOn n A B s b₀ terminal (chart k s) 1 (tailRowsAt n b₀ terminal k)
        ((witnessedLow n b₀ terminal k).filter fun c => columnWord n c = []))| ≤
      0.000292*radiusVolume n A B := by
  let T := mainBoxes n b₀ terminal
  let S := T.filter fun k => (columnsLow n b₀ terminal k).Nonempty
  let near (k : Cell) := 0.374*height2 n ≤ (k.1:ℝ)
  let U := S.filter near
  let F := S.filter (fun k => ¬near k)
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let Nrm := primeNorm 0.124 L
  let Tight := primeNorm 0.374 L
  let price (k : Cell) := boxPrice (2^k.1) (2^k.2) (reference n) r (rho n b₀ terminal k)
  have logLow : 684.8 ≤ L := log_floor height
  have lp : 0 < L := by linarith only [logLow]
  have r0 : 0 ≤ r := by unfold r; positivity
  have n0 : 0 ≤ Nrm := prime_norm_nonneg (by norm_num)
  have tight0 : 0 ≤ Tight := prime_norm_nonneg (by norm_num)
  have ncap : Nrm ≤ 0.2271 := prime_norm_le logLow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tcap : Tight ≤ 0.0378 := prime_norm_le logLow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Vnorm : 0 < (31/250:ℝ)*L := by positivity
  have paid {N B cap : ℝ} (cap0 : 0 ≤ cap)
      (normed : (31/250:ℝ)/0.56*L*N*B ≤ cap) : N*B ≤ cap*Volume.sieveVolume (cutoff n) := by
    have first : N*B ≤ cap*(0.56/((31/250:ℝ)*L)) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ Vnorm).mpr
      calc
        _ = ((31/250:ℝ)/0.56*L*N*B)*0.56 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right normed (by norm_num)
    exact first.trans (mul_le_mul_of_nonneg_left volume cap0)
  have nearCredit : Tight*budget (height2 n) (-0.019) ≤ 0.000276*Volume.sieveVolume (cutoff n) := by
    apply paid (by norm_num)
    exact normalized height tight0 tcap (by norm_num; linarith only [Real.log_two_gt_d9])
      (dyad_bound (-18.772) 2.234e-6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num)
  have farCredit : Nrm*budget (height2 n) (-0.026) ≤ 0.000015*Volume.sieveVolume (cutoff n) := by
    apply paid (by norm_num)
    exact normalized height n0 ncap (by norm_num; linarith only [Real.log_two_gt_d9])
      (dyad_bound (-25.688) 1.85e-8 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num)
  have sub : S ⊆ T := filter_subset _ _
  have Usub : U ⊆ S := filter_subset _ _
  have Fsub : F ⊆ S := filter_subset _ _
  have allowed : S ⊆ OccupiedSupport.boxesAt n 0 b₀ terminal := sub.trans main_boxes_covered
  have geom (k : Cell) (hk : k∈S) : (k.2:ℝ) ≤ 0.162*height2 n ∧ (k.1:ℝ)+k.2 ≤ 0.55*height2 n := by
    have all := OccupiedBoxGeometry.box_bounds_at (by linarith only [logLow] : 1 ≤ logReference n)
      (by norm_num : b₀ ≤ 0.467) choices (allowed hk)
    simpa only [show (3*(0.55-b₀)/2:ℝ)=0.162 by norm_num] using all.2
  have long (k : Cell) (hk : k∈S) := long_le large (mem_filter.mp hk).2
  have lip (k : Cell) (hk : k∈S) : 0 < k.1 := by
    have side := (mem_filter.mp (mem_filter.mp (sub hk)).1).2.1
    exact_mod_cast (show (0:ℝ) < k.1 by linarith only [side,height])
  have nearSpatial : (∑ k∈U,price k) ≤ r*budget (height2 n) (-0.019) := by
    simpa only [show ((0.55+0.162)/2-0.375:ℝ)= -0.019 by norm_num] using
      spatial_sum (top:=0.55) theta (by positivity) height large choices rad U
        (fun k hk => long k (Usub hk)) (fun k hk => ⟨(geom k (Usub hk)).1,
          (geom k (Usub hk)).2,(geom k (Usub hk)).2⟩)
  have farSpatial : (∑ k∈F,price k) ≤ r*budget (height2 n) (-0.026) := by
    simpa only [show ((0.536+0.162)/2-0.375:ℝ)= -0.026 by norm_num] using
      spatial_sum (top:=0.536) theta (by positivity) height large choices rad F
        (fun k hk => long k (Fsub hk)) (fun k hk => by
          have geo := geom k (Fsub hk)
          have far := (lt_of_not_ge (mem_filter.mp hk).2).le
          exact ⟨geo.1,geo.2,by linarith only [far,geo.1]⟩)
  have wt : 0 < shiftWidth L := by simp [shiftWidth]
  apply abs_mean_le wt
  intro s _ t _
  simp_rw [EmptyMiddleSplitTensor.folded_eq large chart read]
  let f (k : Cell) := pieceLow n A B (s+t) b₀ terminal k
  have cover : (∑ k∈S,f k) = ∑ k∈T,f k := by
    apply sum_subset sub
    intro k hk off
    have empty : columnsLow n b₀ terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun present => off (mem_filter.mpr ⟨hk,present⟩))
    simp [f,pieceLow,empty]
  change |∑ k∈T,f k| ≤ _
  rw [←cover,←sum_filter_add_sum_filter_not S near f]
  have nearTerm : |∑ k∈U,f k| ≤ 0.000276*(r*Volume.sieveVolume (cutoff n)) := by
    calc
      _ ≤ ∑ k∈U,|f k| := abs_sum_le_sum_abs _ _
      _ ≤ Tight*(∑ k∈U,price k) := by
        rw [mul_sum]
        exact sum_le_sum (fun k hk => by
            exact EmptyMiddleSplitTensor.piece_bound_of_floor (tag:=0.374) theta
              (by linarith only [logLow]) (by norm_num) large (lip k (Usub hk))
              hn ha hab hb wide choices (allowed (Usub hk)) (by norm_num)
              (by linarith only [logLow]) (fun c hc =>
                EmptyMiddleSplitTensor.mark_floor_from_axis large (mem_filter.mp hk).2 hc))
      _ ≤ Tight*(r*budget (height2 n) (-0.019)) := mul_le_mul_of_nonneg_left nearSpatial tight0
      _ = r*(Tight*budget (height2 n) (-0.019)) := by ring
      _ ≤ r*(0.000276*Volume.sieveVolume (cutoff n)) :=
        mul_le_mul_of_nonneg_left nearCredit r0
      _ = _ := by ring
  have farTerm : |∑ k∈F,f k| ≤ 0.000015*(r*Volume.sieveVolume (cutoff n)) := by
    calc
      _ ≤ ∑ k∈F,|f k| := abs_sum_le_sum_abs _ _
      _ ≤ Nrm*(∑ k∈F,price k) := by
        rw [mul_sum]
        exact sum_le_sum (fun k hk => by
            exact EmptyMiddleSplitTensor.piece_bound_of_floor (tag:=0.124) theta
              (by linarith only [logLow]) (by norm_num) large (lip k (Fsub hk))
              hn ha hab hb wide choices (allowed (Fsub hk)) (by norm_num)
              (by linarith only [logLow]) (fun c hc =>
                by simpa only [show (31/250:ℝ)=0.124 by norm_num] using
                  EmptyMiddleSplitTensor.mark_floor large (lip k (Fsub hk)) hc))
      _ ≤ Nrm*(r*budget (height2 n) (-0.026)) := mul_le_mul_of_nonneg_left farSpatial n0
      _ = r*(Nrm*budget (height2 n) (-0.026)) := by ring
      _ ≤ r*(0.000015*Volume.sieveVolume (cutoff n)) :=
        mul_le_mul_of_nonneg_left farCredit r0
      _ = _ := by ring
  change |(∑ k∈U,f k)+(∑ k∈F,f k)| ≤ 0.000292*(r*Volume.sieveVolume (cutoff n))
  exact ((abs_add_le _ _).trans (add_le_add nearTerm farTerm)).trans
    (by linarith only [mul_nonneg r0 (Volume.sieveVolume_pos (cutoff n)).le])

#print axioms folded_empty_on_ray

end
end OppermannP2.D9Ray988Empty
