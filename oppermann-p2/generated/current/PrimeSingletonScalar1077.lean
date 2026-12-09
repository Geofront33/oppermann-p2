import PrimeSingletonTensor1077
import ShiftedSingletonScalar1230
import ShiftedAddressesFromVolume

/-! Sum the prime singleton price by the two coordinate ceilings. The
small short coordinates retain the old small-area taper. -/

namespace OppermannP2.PrimeSingletonScalar1077

open Finset Real LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open D9Ray1230Assembly (admissibleTerminal mainBoxes main_boxes_covered sumMean)
open D9Ray1077Assembly (headLow radiusVolume)
open ShiftedSingletonScalar1230 (headFee)
open ShiftedSingletonTensor1230 (head_row_valid)
open ShiftedLowSplit1230 (headShortCoordinates)
open ShiftedExceptional1230 (boundary)
open ShiftedTailTransport (comparisonAddressSize)
open ScoreSieveWordMasks (comparisonCost)
open ScoreSieveShiftedMass (shiftWidth)
open PrimeSingletonTensor1077 (selectedDiagonal primeDiagonal price head_price_point)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half G_quarter)
open ShiftedIdentityTensor (diagonalPrice positivePrice)
open ShiftedIdentityMoments (diagonalFactor diagonalMoment positiveFactor positiveMoment)
open ImprovedInverseMoments (halfBudget threeQuartersBudget)
open private dyad_pos dyad_order dyad_add dyad_inv dyad_rpow G_pos cast_axis
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private radius_D radius_P from ShiftedIdentityScalar
open private reciprocal_ray from ShiftedIdentityMoments
open private actual_short_cap decay_integer from ShiftedSingletonScalar1230
open private threeQuarters_coefficient_le G_one from ImprovedInverseMoments
open private half_coefficient geometric_threeQuarters from FeeWeightedInverse
open private abs_mean_le from ShiftedFoldPaid
open scoped Classical

noncomputable section

private theorem coordinate_moment (T : Finset Cell) {a b c : ℝ} (ap : 0 < a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (long : ∀ x∈T, (x.1:ℝ) ≤ c) (short : ∀ x∈T,(x.2:ℝ) ≤ b) :
    (∑ x∈T,dyad (a*x.1)) ≤ (b+1)*G a*dyad (a*c) := by
  let I := range (⌊c⌋₊+1)
  let J := range (⌊b⌋₊+1)
  have inside : T ⊆ I ×ˢ J := fun x hx => mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (long x hx))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (short x hx)))⟩
  have axis (i : ℕ) (hi : i ∈ I) : (i:ℝ) ≤ c := by
    exact (show (i:ℝ) ≤ (⌊c⌋₊:ℝ) by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)).trans (Nat.floor_le c0)
  have moment := geometric_from_top I (c:=0) (v:=a*c) ap (fun i hi => by
    simpa only [add_zero] using mul_le_mul_of_nonneg_left (axis i hi) ap.le)
  simp only [add_zero] at moment
  have count : (J.card:ℝ) ≤ b+1 := by
    simp only [J,card_range,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le b0]
  calc
    _ ≤ ∑ x∈I ×ˢ J,dyad (a*x.1) := sum_le_sum_of_subset_of_nonneg inside
      (fun _ _ _ => (dyad_pos _).le)
    _ = (J.card:ℝ)*(∑ i∈I,dyad (a*i)) := by simp only [sum_product,sum_const,nsmul_eq_mul,mul_sum]
    _ ≤ (b+1)*(G a*dyad (a*c)) := mul_le_mul count moment (sum_nonneg (fun _ _ => (dyad_pos _).le))
      (by positivity)
    _ = _ := by ring

theorem fee_growth_at {n : ℕ} {anchorHeight : ℝ} (positive : 0 < anchorHeight)
    (boundHeight : anchorHeight ≤ 1077) (height : anchorHeight ≤ height2 n) :
    0 ≤ headFee n ∧ headFee n ≤ 10.647*(height2 n/anchorHeight) := by
  let y := height2 n/anchorHeight
  have y1 : 1 ≤ y := (one_le_div positive).mpr height
  have anchor : 0 < anchorHeight*log 2  := mul_pos positive (log_pos (by norm_num))
  have floor : anchorHeight*log 2 ≤ logReference n := by
    rw [←height2_log]
    exact mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num))
  have size : (1104:ℝ)*(anchorHeight*log 2)+4 ≤ 1000000 := by
    have low := mul_le_mul_of_nonneg_right boundHeight (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    nlinarith only [low,Real.log_two_lt_d9]
  have bound := ShiftedAddresses.padded_cost_growth anchor floor size
  have eq : logReference n/(anchorHeight*log 2)=y := by
    rw [←height2_log]; unfold y; field_simp [ne_of_gt (log_pos (by norm_num : (1:ℝ)<2))]
  have domain : ShiftedAddresses.paddedSize n=comparisonAddressSize n := by
    unfold ShiftedAddresses.paddedSize comparisonAddressSize
    exact max_comm _ _
  rw [domain,eq] at bound
  have size0 : (1:ℝ) ≤ comparisonAddressSize n := (by norm_num : (1:ℝ)≤1000000).trans (le_max_right _ _)
  have J0 : 0 ≤ comparisonCost (comparisonAddressSize n) := by unfold comparisonCost; positivity [log_nonneg size0]
  change 0 ≤ 0.896*(2*comparisonCost (comparisonAddressSize n)+1) ∧
    0.896*(2*comparisonCost (comparisonAddressSize n)+1) ≤ 10.647*y
  exact ⟨by positivity,by linarith only [bound,y1,zero_le_one.trans y1]⟩

private theorem fee_growth {n : ℕ} (height : 1077 ≤ height2 n) :
    0 ≤ headFee n ∧ headFee n ≤ 10.647*(height2 n/1077) :=
  fee_growth_at (by norm_num) le_rfl height

private theorem primary_diagonal (k : Cell) {h r : ℝ} (rad : 0.4949*dyad (h/2) ≤ r) :
    primeDiagonal (2^k.1) (2^k.2) r ≤
      diagonalFactor 0.4949 h*(0.271*dyad ((1/2:ℝ)*k.1)) := by
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have scale := reciprocal_ray (by norm_num : (0:ℝ)<0.4949) rad (p:=1/2) (by norm_num)
  have root : sqrt (((2^k.1:ℕ):ℝ)/r) = dyad ((1/2:ℝ)*k.1)*(r^(1/2:ℝ))⁻¹ := by
    rw [cast_axis,sqrt_div (dyad_pos _).le,sqrt_eq_rpow (dyad (k.1:ℝ)),dyad_rpow,
      sqrt_eq_rpow r,mul_comm (k.1:ℝ),div_eq_mul_inv]
  unfold primeDiagonal diagonalFactor
  rw [root]
  calc
    _ ≤ (6.27/8)*0.271*(dyad ((1/2:ℝ)*k.1)*(r^(1/2:ℝ))⁻¹)*1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity [dyad_pos ((1/2:ℝ)*k.1)])
    _ ≤ (6.27/8)*0.271*(dyad ((1/2:ℝ)*k.1)*((0.4949:ℝ)^(-(1/2):ℝ)*dyad (-(1/2:ℝ)*h/2)))*1 := by
      have d0 := (dyad_pos ((1/2:ℝ)*k.1)).le
      gcongr
    _ = _ := by rw [show -(1/2:ℝ)*h/2=-h/4 by ring]; ring

private theorem shallow_diagonal (k : Cell) {h r : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (long : (k.1:ℝ) ≤ 0.4444*h) (short : (k.2:ℝ) ≤ 0.04*h) :
    diagonalPrice (2^k.1) (2^k.2) r ≤
      diagonalFactor 0.4949 h*(70*(h/1077)*dyad (-0.0234*h)*dyad ((1/2:ℝ)*k.1)) := by
  let y := h/1077
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1077).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 := zero_le_one.trans y1
  have heq : h=1077*y := by unfold y; ring
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have clip : HeadTailDiagonal.clip (3/2) (11/5) r k ≤ 10*dyad (-0.0234*h) := by
    have area : dyad ((k.1:ℝ)+k.2) ≤ dyad (0.4844*h) := dyad_order (by linarith only [long,short])
    have ratio : (11/5:ℝ)*dyad ((k.1:ℝ)+k.2)/r ≤ (11/5/0.4949:ℝ)*dyad (-0.0156*h) := by
      calc
        _ ≤ ((11/5:ℝ)*dyad (0.4844*h))/r := by gcongr
        _ ≤ ((11/5:ℝ)*dyad (0.4844*h))/(0.4949*dyad (h/2)) :=
          div_le_div_of_nonneg_left (by positivity [dyad_pos (0.4844*h)])
            (mul_pos (by norm_num) (dyad_pos _)) rad
        _ = _ := by
          rw [div_eq_mul_inv,mul_inv_rev,dyad_inv,show -0.0156*h=0.4844*h+-(h/2) by ring,dyad_add]
          ring
    have coeff : ((11/5/0.4949:ℝ)^(3/2:ℝ)) ≤ 10 := by
      rw [show (3/2:ℝ)=(1/2)*3 by norm_num,rpow_mul (by norm_num : (0:ℝ)≤11/5/0.4949),
        show (3:ℝ)=((3:ℕ):ℝ) from rfl,rpow_natCast,←sqrt_eq_rpow]
      exact (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ :
        sqrt (11/5/0.4949:ℝ) ≤ 2.12) 3).trans (by norm_num)
    unfold HeadTailDiagonal.clip
    refine (min_le_right _ _).trans ((rpow_le_rpow (by positivity [dyad_pos ((k.1:ℝ)+k.2)]) ratio
      (by norm_num : (0:ℝ)≤3/2)).trans ?_)
    rw [mul_rpow (by norm_num) (dyad_pos _).le,dyad_rpow,show -0.0156*h*(3/2:ℝ)= -0.0234*h by ring]
    exact mul_le_mul_of_nonneg_right coeff (dyad_pos _).le
  have root : sqrt (8+log 2*(k.2:ℝ)) ≤ 7*y := by
    apply sqrt_le_iff.mpr
    have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have log1 : log (2:ℝ) ≤ 0.69315 := by linarith only [Real.log_two_lt_d9]
    have bounds := (mul_le_mul_of_nonneg_left short log0).trans
      (mul_le_mul_of_nonneg_right log1 (by positivity : 0 ≤ (0.04:ℝ)*h))
    have y2 : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
    exact ⟨by positivity,by nlinarith only [bounds,heq,y1,y2]⟩
  have factor0 : 0 ≤ diagonalFactor 0.4949 h := by unfold diagonalFactor; positivity [dyad_pos (-h/4)]
  refine (ShiftedIdentityMoments.diagonal_le k (by norm_num) rad).trans (mul_le_mul_of_nonneg_left ?_ factor0)
  unfold diagonalMoment
  calc
    _ ≤ dyad ((1/2:ℝ)*k.1)*(10*dyad (-0.0234*h))*(7*y) := by
      have a0 := (dyad_pos ((1/2:ℝ)*k.1)).le
      have b0 := (dyad_pos (-0.0234*h)).le
      gcongr
    _ = _ := by unfold y; ring

private def budget (h : ℝ) : ℝ :=
  let y := h/1077
  138.696*y*dyad (-0.0278*h)+11738*y^2*dyad (-0.0512*h)+
    978*dyad (-0.038*h)+400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h)

private def correction (h : ℝ) : ℝ := 1200*(h/1077)*dyad (-0.0556*h)

set_option maxHeartbeats 550000 in
private theorem diagonal_sum {n : ℕ} {r : ℝ} (height : 1077 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4444*height2 n) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*height2 n) :
    (∑ x∈T,selectedDiagonal n r x) ≤
      138.696*(height2 n/1077)*dyad (-0.0278*height2 n)+11738*(height2 n/1077)^2*dyad (-0.0512*height2 n) := by
  let h := height2 n
  let y := h/1077
  let F := diagonalFactor 0.4949 h
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1077).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 := zero_le_one.trans y1
  have eq : h=1077*y := by unfold y; ring
  have F0 : 0 ≤ F := by unfold F diagonalFactor; positivity [dyad_pos (-h/4)]
  have Fcap : F ≤ (6.27/8)*1.4215*dyad (-h/4) := by
    unfold F diagonalFactor
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left radius_D (by norm_num)) (dyad_pos _).le
  have Fc0 : 0 ≤ (6.27/8)*1.4215*dyad (-h/4) := by positivity [dyad_pos (-h/4)]
  have G0 := (G_pos (s:=1/2) (by norm_num)).le
  have d0 := (dyad_pos (0.2222*h)).le
  have d1 := (dyad_pos (-0.0234*h)).le
  let big := T.filter fun x => 0.04*h ≤ (x.2:ℝ)
  let small := T.filter fun x => ¬ 0.04*h ≤ (x.2:ℝ)
  have bsum := coordinate_moment big (a:=1/2) (b:=0.124*h) (c:=0.4444*h) (by norm_num)
    (by positivity) (by positivity) (fun x hx => long x (mem_filter.mp hx).1)
    (fun x hx => short x (mem_filter.mp hx).1)
  have ssum := coordinate_moment small (a:=1/2) (b:=0.04*h) (c:=0.4444*h) (by norm_num)
    (by positivity) (by positivity) (fun x hx => long x (mem_filter.mp hx).1)
    (fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le)
  have ex : (1/2:ℝ)*(0.4444*h)=0.2222*h := by ring
  rw [ex] at bsum ssum
  have B : (∑ x∈big,selectedDiagonal n r x) ≤ 138.696*y*dyad (-0.0278*h) := by
    have point (x : Cell) (hx : x∈big) : selectedDiagonal n r x ≤
        F*(0.271*dyad ((1/2:ℝ)*x.1)) := by
      rw [selectedDiagonal,ite_eq_left (mem_filter.mp hx).2]
      exact primary_diagonal x rad
    have total := sum_le_sum point
    simp only [←mul_sum] at total
    have count : 0.124*h+1 ≤ (0.124*1077+1)*y := by linarith only [eq,y1]
    calc
      _ ≤ F*(0.271*((0.124*h+1)*G (1/2)*dyad (0.2222*h))) := total.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bsum (by norm_num)) F0)
      _ ≤ ((6.27/8)*1.4215*dyad (-h/4))*
          (0.271*(((0.124*1077+1)*y)*3.41422*dyad (0.2222*h))) := by
        gcongr <;> first | exact G_half | exact Fc0
      _ = ((6.27/8)*1.4215*0.271*(0.124*1077+1)*3.41422)*y*dyad (-0.0278*h) := by
        rw [show -0.0278*h=-h/4+0.2222*h by ring,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) y0) (dyad_pos _).le
  have S : (∑ x∈small,selectedDiagonal n r x) ≤ 11738*y^2*dyad (-0.0512*h) := by
    have point (x : Cell) (hx : x∈small) : selectedDiagonal n r x ≤
        F*(70*y*dyad (-0.0234*h)*dyad ((1/2:ℝ)*x.1)) := by
      rw [selectedDiagonal,ite_eq_right (mem_filter.mp hx).2]
      exact shallow_diagonal x height rad (long x (mem_filter.mp hx).1) (lt_of_not_ge (mem_filter.mp hx).2).le
    have total := sum_le_sum point
    simp only [←mul_sum] at total
    have c0 : 0 ≤ 70*y*dyad (-0.0234*h) := by positivity
    have count : 0.04*h+1 ≤ (0.04*1077+1)*y := by linarith only [eq,y1]
    calc
      _ ≤ F*(70*y*dyad (-0.0234*h)*((0.04*h+1)*G (1/2)*dyad (0.2222*h))) := total.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ssum c0) F0)
      _ ≤ ((6.27/8)*1.4215*dyad (-h/4))*
          (70*y*dyad (-0.0234*h)*(((0.04*1077+1)*y)*3.41422*dyad (0.2222*h))) := by
        gcongr <;> first | exact G_half | exact Fc0
      _ = ((6.27/8)*1.4215*70*(0.04*1077+1)*3.41422)*y^2*dyad (-0.0512*h) := by
        rw [show -0.0512*h=(-h/4+0.2222*h)+(-0.0234*h) by ring,dyad_add,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y)) (dyad_pos _).le
  rw [←sum_filter_add_sum_filter_not T (fun x => 0.04*h ≤ (x.2:ℝ)) (selectedDiagonal n r)]
  exact add_le_add B S

set_option maxHeartbeats 500000 in
theorem other_moments {n : ℕ} {r : ℝ} (xp : 0 < reference n) (height : 1027 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*height2 n)
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,positivePrice (2^x.1) (2^x.2) (reference n) r 1) ≤ 978*dyad (-0.038*height2 n) ∧
    (∑ x∈T,ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (reference n) r 1) ≤
      400*dyad (-0.0484625*height2 n)+256*height2 n*dyad (-0.075*height2 n) := by
  let h := height2 n
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1027).trans height
  have X : reference n=dyad h := by unfold dyad; rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have sr := ImprovedInverseMoments.mixed_moment (rho:=fun _ => 1) T (a:=1/2) (t:=1/2)
    (by norm_num) (by norm_num) area short (fun _ _ => le_rfl)
  have moment : (∑ x∈T,positiveMoment 1 x) ≤ dyad (0.337*h)*G (1/2)*G (1/2) := by
    simpa only [positiveMoment,show ((1/2:ℝ)+1/2)=1 by norm_num,one_mul,
      show (1/2:ℝ)*(0.55*height2 n)+(1/2:ℝ)*(0.124*height2 n)=0.337*height2 n by ring] using sr
  have P : (∑ x∈T,positivePrice (2^x.1) (2^x.2) (dyad h) r 1) ≤ 978*dyad (-0.038*h) := by
    let F := positiveFactor 0.4949 h
    have F0 : 0 ≤ F := by unfold F positiveFactor; positivity [dyad_pos (-3*h/8)]
    have S2 : sqrt (2:ℝ) ≤ 1.414214 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have hg := G_half
    have g0 := (G_pos (s:=1/2) (by norm_num)).le
    have p := sum_le_sum (s:=T) (fun x _ => ShiftedIdentityMoments.positive_le x (by norm_num) zero_le_one rad)
    rw [←mul_sum] at p
    calc
      _ ≤ F*(dyad (0.337*h)*G (1/2)*G (1/2)) := p.trans (mul_le_mul_of_nonneg_left moment F0)
      _ ≤ (24.6*1.414214*2.40910)*dyad (-3*h/8)*(dyad (0.337*h)*3.41422*3.41422) := by
        unfold F positiveFactor
        have d0 := (dyad_pos (-3*h/8)).le
        have d1 := (dyad_pos (0.337*h)).le
        gcongr <;> exact radius_P
      _ = (24.6*1.414214*2.40910*3.41422^2)*dyad (-0.038*h) := by
        rw [show -0.038*h=-3*h/8+0.337*h by ring,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le
  have inv := ImprovedInverseMoments.normalized_sum T (rho:=fun _ => 1) h0 (by norm_num) rad
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) area
    (fun x hx => (short x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) h0))
  have I : (∑ x∈T,ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (dyad h) r 1) ≤
      400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h) := by
    refine inv.trans (add_le_add ?_ ?_)
    · unfold halfBudget
      have h3 := geometric_threeQuarters
      have h4 := G_quarter
      have h0 := (G_pos (s:=3/4) (by norm_num)).le
      have h1 := (G_pos (s:=1/4) (by norm_num)).le
      calc
        _ ≤ (25.3*2.468*6.2853)*dyad (-0.0484625*h) := by
          have d := (dyad_pos (-0.0484625*h)).le
          gcongr <;> exact half_coefficient
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le
    · unfold threeQuartersBudget
      rw [G_one]
      have linear : 0.15615*h+1 ≤ h := by linarith only [height]
      have decay := (dyad_pos (-0.075*h)).le
      calc
        _ ≤ 128*2*h*dyad (-0.075*h) := by gcongr <;> exact threeQuarters_coefficient_le
        _ = _ := by ring
  rw [X]
  exact ⟨P,I⟩

set_option maxHeartbeats 500000 in
private theorem spatial_sum {n : ℕ} {r : ℝ} (xp : 0 < reference n) (height : 1077 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4444*height2 n) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*height2 n)
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,price n r x) ≤ r*budget (height2 n) := by
  let h := height2 n
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  obtain ⟨P,I⟩ := other_moments xp (by linarith only [height]) rad T short area
  have D := diagonal_sum height rad T long short
  unfold price
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [sum_add_distrib,sum_add_distrib]
  unfold budget
  linarith only [D,P,I]

theorem correction_sum_at {h r anchor : ℝ}
    (positive : 0 < anchor) (upper : anchor ≤ 1077) (height : anchor ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4444*h) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*h) :
    (∑ x∈T,2*dyad x.1) ≤ r*(1200*(h/anchor)*dyad (-0.0556*h)) := by
  let y := h/anchor
  have h0 : 0 ≤ h := positive.le.trans height
  have y1 : 1 ≤ y := (one_le_div positive).mpr height
  have y0 := zero_le_one.trans y1
  have eq : h=anchor*y := by unfold y; field_simp [positive.ne']
  have count : 0.124*h+1 ≤ (0.124*1077+1)*y := by nlinarith only [eq,y1,mul_le_mul_of_nonneg_right upper y0]
  have raw := coordinate_moment T (a:=1) (b:=0.124*h) (c:=0.4444*h) (by norm_num)
    (by positivity) (by positivity) long short
  simp only [G_one,one_mul] at raw
  have core : (∑ x∈T,2*dyad x.1) ≤ (0.4949*dyad (h/2))*(1200*y*dyad (-0.0556*h)) := by
    rw [←mul_sum]
    calc
      _ ≤ 2*((0.124*h+1)*2*dyad (0.4444*h)) := mul_le_mul_of_nonneg_left raw (by norm_num)
      _ ≤ 2*(((0.124*1077+1)*y)*2*dyad (0.4444*h)) := by
        have d := (dyad_pos (0.4444*h)).le
        gcongr
      _ ≤ (0.4949*dyad (h/2))*(1200*y*dyad (-0.0556*h)) := by
        rw [show 0.4444*h=h/2+(-0.0556*h) by ring,dyad_add]
        nlinarith only [mul_nonneg y0 (mul_nonneg (dyad_pos (h/2)).le (dyad_pos (-0.0556*h)).le)]
  exact core.trans (mul_le_mul_of_nonneg_right rad (by unfold y; positivity [dyad_pos (-0.0556*h)]))

private theorem correction_sum {h r : ℝ} (height : 1077 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4444*h) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*h) :
    (∑ x∈T,2*dyad x.1) ≤ r*correction h :=
  correction_sum_at (by norm_num) le_rfl height rad T long short

private theorem decay {h : ℝ} (height : 1077 ≤ h) (k : ℕ) {rate cap : ℝ}
    (slope : (k:ℝ)/1077+log 2*rate ≤ 0) (first : dyad (rate*1077) ≤ cap) :
    (h/1077)^k*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1077) height k slope).trans first

set_option maxHeartbeats 550000 in
private theorem normalized {n : ℕ} (height : 1077 ≤ height2 n) :
    (31/250:ℝ)/0.56*logReference n*(headFee n*budget (height2 n)+correction (height2 n)) ≤ 0.000239 := by
  let h := height2 n
  let y := h/1077
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1077).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have hp : h=1077*y := by unfold y; ring
  have L0 : 0 ≤ logReference n := by rw [←height2_log]; exact mul_nonneg h0 (log_nonneg (by norm_num))
  have Lcap : logReference n ≤ 746.52*y := by
    rw [←height2_log]
    have m := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold y h at *
    linarith only [m,h0]
  obtain ⟨fee0,fee⟩ := fee_growth height
  have B0 : 0 ≤ budget h := by
    unfold budget
    positivity [dyad_pos (-0.0278*h),dyad_pos (-0.0512*h),dyad_pos (-0.038*h),
      dyad_pos (-0.0484625*h),dyad_pos (-0.075*h)]
  have C0 : 0 ≤ correction h := by unfold correction; positivity [dyad_pos (-0.0556*h)]
  have D : y^3*dyad (-0.0278*h) ≤ 9.73e-10 := decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-29.9406) 9.73e-10 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have S : y^4*dyad (-0.0512*h) ≤ 3e-17 := decay height 4 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-55.1424) 3e-17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have P : y^2*dyad (-0.038*h) ≤ 4.81e-13 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-40.926) 4.81e-13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have I : y^2*dyad (-0.0484625*h) ≤ 1/(2:ℝ)^52 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (decay_integer (m:=52) (by norm_num))
  have J : y^3*dyad (-0.075*h) ≤ 5e-25 := decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-80.775) 5e-25 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have C : y^2*dyad (-0.0556*h) ≤ 1/(2:ℝ)^59 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (decay_integer (m:=59) (by norm_num))
  let A : ℝ := (31/250)/0.56*746.52
  calc
    _ ≤ (31/250:ℝ)/0.56*(746.52*y)*((10.647*y)*budget h+correction h) := by gcongr
    _ = A*(10.647*(138.696*(y^3*dyad (-0.0278*h))+11738*(y^4*dyad (-0.0512*h))+
        978*(y^2*dyad (-0.038*h))+400*(y^2*dyad (-0.0484625*h))+256*1077*(y^3*dyad (-0.075*h)))+
        1200*(y^2*dyad (-0.0556*h))) := by
      unfold A budget correction
      change (31/250:ℝ)/0.56*(746.52*y)*((10.647*y)*(138.696*y*dyad (-0.0278*h)+11738*y^2*dyad (-0.0512*h)+
        978*dyad (-0.038*h)+400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h))+
        1200*y*dyad (-0.0556*h)) = _
      have hc : 256*h=256*1077*y := by linarith only [hp]
      rw [hc]
      ring
    _ ≤ A*(10.647*(138.696*9.73e-10+11738*3e-17+978*4.81e-13+400*(1/(2:ℝ)^52)+256*1077*5e-25)+
        1200*(1/(2:ℝ)^59)) := by gcongr
    _ ≤ _ := by norm_num [A]

theorem singleton_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) :
    |sumMean n (mainBoxes n terminal) (fun k s => headLow n A B s terminal k)| ≤ 0.000239*radiusVolume n A B := by
  let K := mainBoxes n terminal
  let T := K.filter fun k => (headShortCoordinates n boundary terminal k).Nonempty
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  have r0 : 0 ≤ r := by unfold r; positivity
  have W0 : 0 < shiftWidth L := by simp [shiftWidth]
  have logL : 1 ≤ L := by
    have low := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at low
    linarith only [low,Real.log_two_gt_d9]
  have L0 : 0 < L := by linarith only [logL]
  have sub : T ⊆ K := filter_subset _ _
  have covered : T ⊆ OccupiedSupport.boxesAt n 0 boundary terminal := sub.trans main_boxes_covered
  have box (k : Cell) (hk : k∈T) := OccupiedBoxGeometry.box_bounds_at logL
    (by norm_num [boundary] : boundary ≤ 0.467) choices (covered hk)
  have high (k : Cell) (hk : k∈T) : (k.1:ℝ) ≤ 0.4444*h := (box k hk).1
  have short (k : Cell) (hk : k∈T) : (k.2:ℝ) ≤ 0.124*h := actual_short_cap large (mem_filter.mp hk).2
  have area (k : Cell) (hk : k∈T) : (k.1:ℝ)+k.2 ≤ 0.55*h := (box k hk).2.2
  have long (k : Cell) (hk : k∈T) : 0 < k.1 := by
    have side := (mem_filter.mp (mem_filter.mp (sub hk)).1).2.1
    exact_mod_cast (show (0:ℝ)<k.1 by linarith only [side,height])
  have fees := fee_growth height
  have p := spatial_sum (by positivity : 0 < reference n) height rad T high short area
  have c := correction_sum height rad T high short
  have normPrice := normalized height
  have norm : headFee n*budget h+correction h ≤ 0.000239*(0.56/((31/250:ℝ)*L)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (31/250:ℝ)*L)).mpr
    calc
      _ = ((31/250:ℝ)/0.56*L*(headFee n*budget h+correction h))*0.56 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right normPrice (by norm_num)
  apply abs_mean_le W0
  intro s _ t _
  have mask : (∑ k∈T,headLow n A B (s+t) terminal k) = ∑ k∈K,headLow n A B (s+t) terminal k := by
    apply sum_subset sub
    intro k hk absent
    have empty : headShortCoordinates n boundary terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun present => absent (mem_filter.mpr ⟨hk,present⟩))
    simp [headLow,empty]
  rw [←mask]
  calc
    _ ≤ ∑ k∈T,|headLow n A B (s+t) terminal k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈T,(headFee n*price n r k+2*dyad k.1) := sum_le_sum fun k hk =>
      head_price_point theta hn ha hab hb height wide large choices (covered hk) (long k hk)
    _ = headFee n*(∑ k∈T,price n r k)+(∑ k∈T,2*dyad k.1) := by rw [sum_add_distrib,←mul_sum]
    _ ≤ headFee n*(r*budget h)+r*correction h := add_le_add (mul_le_mul_of_nonneg_left p fees.1) c
    _ = r*(headFee n*budget h+correction h) := by ring
    _ ≤ r*(0.000239*(0.56/((31/250:ℝ)*L))) := mul_le_mul_of_nonneg_left norm r0
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume (by norm_num)) r0).trans_eq
      (by unfold r radiusVolume; ring)

#print axioms singleton_on_ray

end
end OppermannP2.PrimeSingletonScalar1077
