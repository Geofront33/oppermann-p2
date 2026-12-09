import PrimeSingletonScalar1077
import PrimeSingletonSplitTensor

/-! The prime-row collision estimate applies from the fixed short index
40. Translate that truncated family before counting its members. The
remaining shallow rows have a stronger geometric area loss. -/
namespace OppermannP2.PrimeSingletonAt1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open ScoreSievePhysicalAxes (mem_ordinarySet)
open TailHeight (height2 height2_log)
open D9Ray1230Assembly (admissibleTerminal sumMean)
open D9SplitChart (mainBoxes main_boxes_covered)
open D9Ray1077Assembly (radiusVolume)
open D9SplitFold (headLow)
open ShiftedSingletonScalar1230 (headFee)
open ShiftedLowSplit1230 (headShortCoordinates)
local notation "b₀" => (0.4425:ℝ)
open ScoreSieveShiftedMass (shiftWidth)
open PrimeSingletonSplitTensor (head_price_point_at selectedDiagonalAt priceAt primeDiagonal)
open PrimeSingletonScalar1077 (fee_growth_at)
open private decay_integer from ShiftedSingletonScalar1230
open PrimeSingletonSplitCuts (head_row_valid)
open ShiftedLowSplit1230 (head_short_word)
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private abs_mean_le from ShiftedFoldPaid
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedIdentityMoments (diagonalFactor diagonalMoment)
open ShiftedIdentityTensor (diagonalPrice positivePrice)
open private coordinate_moment from PrimeSingletonScalar1077
open private reciprocal_ray from ShiftedIdentityMoments
open private radius_P from ShiftedIdentityScalar
open private cast_axis from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open ShiftedIdentityMoments (positiveFactor positiveMoment)
open ImprovedInverseMoments (halfBudget threeQuartersBudget)
open private threeQuarters_coefficient_le G_one from ImprovedInverseMoments
open private half_coefficient geometric_threeQuarters from FeeWeightedInverse
open ShiftedFoldMoments (G_quarter)
open private dyad_pos dyad_order dyad_add dyad_inv dyad_rpow G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private radius_D from ShiftedIdentityScalar
open ShiftedFoldMoments (G_half)

noncomputable section
open scoped Classical

private theorem primary_diagonal (k : Cell) {h r : ℝ} (rad : 0.4949*dyad (h/2) ≤ r) :
    primeDiagonal (2^k.1) (2^k.2) r ≤
      diagonalFactor 0.4949 h*(0.282*dyad ((1/2:ℝ)*k.1)) := by
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have scale := reciprocal_ray (by norm_num : (0:ℝ)<0.4949) rad (p:=1/2) (by norm_num)
  have root : sqrt (((2^k.1:ℕ):ℝ)/r) = dyad ((1/2:ℝ)*k.1)*(r^(1/2:ℝ))⁻¹ := by
    rw [cast_axis,sqrt_div (dyad_pos _).le,sqrt_eq_rpow (dyad (k.1:ℝ)),dyad_rpow,
      sqrt_eq_rpow r,mul_comm (k.1:ℝ),div_eq_mul_inv]
  unfold primeDiagonal diagonalFactor
  rw [root]
  calc
    _ ≤ (6.27/8)*0.282*(dyad ((1/2:ℝ)*k.1)*(r^(1/2:ℝ))⁻¹)*1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity [dyad_pos ((1/2:ℝ)*k.1)])
    _ ≤ (6.27/8)*0.282*(dyad ((1/2:ℝ)*k.1)*((0.4949:ℝ)^(-(1/2):ℝ)*dyad (-(1/2:ℝ)*h/2)))*1 := by
      have d0 := (dyad_pos ((1/2:ℝ)*k.1)).le
      gcongr
    _ = _ := by rw [show -(1/2:ℝ)*h/2=-h/4 by ring]; ring

private theorem other_moments {n : ℕ} {r : ℝ} (xp : 0 < reference n) (height : 8 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*height2 n)
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,positivePrice (2^x.1) (2^x.2) (reference n) r 1) ≤ 978*dyad (-0.038*height2 n) ∧
    (∑ x∈T,ImprovedIdentityInverse.normalizedPrice (2^x.1) (2^x.2) (reference n) r 1) ≤
      400*dyad (-0.0484625*height2 n)+256*height2 n*dyad (-0.075*height2 n) := by
  let h := height2 n
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤8).trans height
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

private theorem correction_sum_at {h r anchor : ℝ}
    (positive : 0 < anchor) (upper : anchor ≤ 1077) (height : anchor ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4425*h) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*h) :
    (∑ x∈T,2*dyad x.1) ≤ r*(1200*(h/anchor)*dyad (-0.0575*h)) := by
  let y := h/anchor
  have h0 : 0 ≤ h := positive.le.trans height
  have y1 : 1 ≤ y := (one_le_div positive).mpr height
  have y0 := zero_le_one.trans y1
  have eq : h=anchor*y := by unfold y; field_simp [positive.ne']
  have count : 0.124*h+1 ≤ (0.124*1077+1)*y := by nlinarith only [eq,y1,mul_le_mul_of_nonneg_right upper y0]
  have raw := coordinate_moment T (a:=1) (b:=0.124*h) (c:=0.4425*h) (by norm_num)
    (by positivity) (by positivity) long short
  simp only [G_one,one_mul] at raw
  have core : (∑ x∈T,2*dyad x.1) ≤ (0.4949*dyad (h/2))*(1200*y*dyad (-0.0575*h)) := by
    rw [←mul_sum]
    calc
      _ ≤ 2*((0.124*h+1)*2*dyad (0.4425*h)) := mul_le_mul_of_nonneg_left raw (by norm_num)
      _ ≤ 2*(((0.124*1077+1)*y)*2*dyad (0.4425*h)) := by
        have d := (dyad_pos (0.4425*h)).le
        gcongr
      _ ≤ (0.4949*dyad (h/2))*(1200*y*dyad (-0.0575*h)) := by
        rw [show 0.4425*h=h/2+(-0.0575*h) by ring,dyad_add]
        nlinarith only [mul_nonneg y0 (mul_nonneg (dyad_pos (h/2)).le (dyad_pos (-0.0575*h)).le)]
  exact core.trans (mul_le_mul_of_nonneg_right rad (by unfold y; positivity [dyad_pos (-0.0575*h)]))

private theorem actual_short_cap {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {b : ℝ}
    (large : 3 ≤ cutoff n) (rows : (headShortCoordinates n b terminal k).Nonempty) :
    (k.2:ℝ) ≤ 0.124*height2 n := by
  obtain ⟨m,hm⟩ := rows
  have word := head_short_word hm
  have read := head_row_valid large hm
  have prime := ScoreSievePhysicalPackets.row_word_prime read.1 (show m∈ScoreSievePhysicalPackets.rowWord m by simp [word])
  have p0 : 0 < (m:ℝ) := Nat.cast_pos.mpr read.2.2.pos
  have lo := log_le_log (Nat.cast_pos.mpr (show 0 < (2:ℕ)^k.2 by positivity))
    (show ((2^k.2:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast (mem_Ico.mp read.2.1).1)
  have up := log_le_log p0 (mem_ordinarySet.mp prime).2.2.le
  rw [log_exp] at up
  push_cast at lo
  rw [log_pow] at lo
  apply le_of_mul_le_mul_of_pos_right _ (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_assoc,height2_log]
  change log (m:ℝ) ≤ (31/250:ℝ)*logReference n at up
  exact lo.trans (by simpa only [show (31/250:ℝ)=0.124 by norm_num] using up)

private theorem shallow_diagonal (k : Cell) {h r : ℝ} (rad : 0.4949*dyad (h/2) ≤ r)
    (areaTop : (k.1:ℝ)+k.2 ≤ 0.4815*h) (short : k.2 ≤ 39) :
    diagonalPrice (2^k.1) (2^k.2) r ≤
      diagonalFactor 0.4949 h*(70*dyad (-0.02775*h)*dyad ((1/2:ℝ)*k.1)) := by
  have shortR : (k.2:ℝ) ≤ 39 := by exact_mod_cast short
  have area : dyad ((k.1:ℝ)+k.2) ≤ dyad (0.4815*h) :=
    dyad_order areaTop
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have ratio : (11/5:ℝ)*dyad ((k.1:ℝ)+k.2)/r ≤ (11/5/0.4949:ℝ)*dyad (-0.0185*h) := by
    calc
      _ ≤ ((11/5:ℝ)*dyad (0.4815*h))/r := by gcongr
      _ ≤ ((11/5:ℝ)*dyad (0.4815*h))/(0.4949*dyad (h/2)) :=
        div_le_div_of_nonneg_left (by positivity [dyad_pos (0.4815*h)])
          (mul_pos (by norm_num) (dyad_pos _)) rad
      _ = _ := by
        rw [div_eq_mul_inv,mul_inv_rev,dyad_inv,
          show -0.0185*h=0.4815*h+-(h/2) by ring,dyad_add]
        ring
  have coeff : ((11/5/0.4949:ℝ)^(3/2:ℝ)) ≤ 10 := by
    rw [show (3/2:ℝ)=(1/2)*3 by norm_num,rpow_mul (by norm_num : (0:ℝ)≤11/5/0.4949),
      show (3:ℝ)=((3:ℕ):ℝ) from rfl,rpow_natCast,←sqrt_eq_rpow]
    exact (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ :
      sqrt (11/5/0.4949:ℝ) ≤ 2.12) 3).trans (by norm_num)
  have clip : HeadTailDiagonal.clip (3/2) (11/5) r k ≤ 10*dyad (-0.02775*h) := by
    unfold HeadTailDiagonal.clip
    refine (min_le_right _ _).trans ((rpow_le_rpow (by positivity [dyad_pos ((k.1:ℝ)+k.2)]) ratio
      (by norm_num : (0:ℝ)≤3/2)).trans ?_)
    rw [mul_rpow (by norm_num) (dyad_pos _).le,dyad_rpow,
      show -0.0185*h*(3/2:ℝ)= -0.02775*h by ring]
    exact mul_le_mul_of_nonneg_right coeff (dyad_pos _).le
  have root : sqrt (8+log 2*(k.2:ℝ)) ≤ 7 := by
    apply sqrt_le_iff.mpr
    have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have log1 : log (2:ℝ) ≤ 0.69315 := by linarith only [Real.log_two_lt_d9]
    have product := (mul_le_mul_of_nonneg_left shortR log0).trans
      (mul_le_mul_of_nonneg_right log1 (by norm_num : (0:ℝ) ≤ 39))
    exact ⟨by norm_num,by linarith only [product]⟩
  have factor0 : 0 ≤ diagonalFactor 0.4949 h := by
    unfold diagonalFactor
    positivity [dyad_pos (-h/4)]
  refine (ShiftedIdentityMoments.diagonal_le k (by norm_num) rad).trans (mul_le_mul_of_nonneg_left ?_ factor0)
  unfold diagonalMoment
  have l0 := (dyad_pos ((1/2:ℝ)*k.1)).le
  have d0 := (dyad_pos (-0.02775*h)).le
  calc
    _ ≤ dyad ((1/2:ℝ)*k.1)*(10*dyad (-0.02775*h))*7 := by gcongr
    _ = _ := by ring

private theorem coordinate_moment_above (T : Finset Cell) {a b c : ℝ} (j : ℕ)
    (ap : 0 < a) (b0 : 0 ≤ b-j) (c0 : 0 ≤ c)
    (long : ∀ x∈T, (x.1:ℝ) ≤ c) (short : ∀ x∈T,(x.2:ℝ) ≤ b)
    (above : ∀ x∈T,j ≤ x.2) :
    (∑ x∈T,dyad (a*x.1)) ≤ (b-j+1)*G a*dyad (a*c) := by
  let shift (x : Cell) : Cell := (x.1,x.2-j)
  have injections : Set.InjOn shift (↑T : Set Cell) := by
    intro x hx y hy eq
    have lo := above x hx
    have hi := above y hy
    have eqY : x.2-j = y.2-j := congrArg Prod.snd eq
    have eqX := congrArg (fun z : Cell => z.1) eq
    exact Prod.ext eqX (by omega)
  have shiftedLong (x : Cell) (hx : x∈T.image shift) : (x.1:ℝ) ≤ c := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact long y hy
  have shiftedShort (x : Cell) (hx : x∈T.image shift) : (x.2:ℝ) ≤ b-j := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have lo := above y hy
    change ((y.2-j:ℕ):ℝ) ≤ b-j
    rw [Nat.cast_sub lo]
    exact sub_le_sub_right (short y hy) _
  calc
    _ = ∑ x∈T.image shift,dyad (a*x.1) :=
      (sum_image (f := fun x : Cell => dyad (a*x.1)) injections).symm
    _ ≤ _ := coordinate_moment (T.image shift) ap b0 c0 shiftedLong shiftedShort

/-- A single diagonal estimate for the actual prime-row price, using fixed
row support on the shallow piece and the same density constant everywhere
else. In particular, the density price does not need to be re-certified at
each new height. -/
theorem diagonal_sum_at {h r b : ℝ} (height : 40 ≤ 0.124*h) (b0 : 0 ≤ b)
    (shallowArea : b*h+39 ≤ 0.4815*h) (rad : 0.4949*dyad (h/2) ≤ r)
    (T : Finset Cell) (long : ∀ x∈T,(x.1:ℝ) ≤ b*h)
    (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*h) :
    (∑ x∈T,selectedDiagonalAt 40 r x) ≤
      1.073*(0.124*h-39)*dyad ((b/2-0.25)*h)+10653*dyad ((b/2-0.27775)*h) := by
  let big := T.filter fun x => (40:ℝ) ≤ (x.2:ℝ)
  let small := T.filter fun x => ¬(40:ℝ) ≤ (x.2:ℝ)
  let F := diagonalFactor 0.4949 h
  have F0 : 0 ≤ F := by unfold F diagonalFactor; positivity [dyad_pos (-h/4)]
  have Fcap : F ≤ (6.27/8)*1.4215*dyad (-h/4) := by
    unfold F diagonalFactor
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left radius_D (by norm_num)) (dyad_pos _).le
  have Fc0 : 0 ≤ (6.27/8)*1.4215*dyad (-h/4) := by positivity [dyad_pos (-h/4)]
  have h0 : 0 ≤ h := by linarith only [height]
  have smallBound (x : Cell) (hx : x ∈ small) : x.2 ≤ 39 := by
    have hlt := lt_of_not_ge (mem_filter.mp hx).2
    have nlt : x.2 < 40 := by exact_mod_cast hlt
    omega
  have deep0 : 0 ≤ (0.124:ℝ)*h-40 := sub_nonneg.mpr height
  have rowCount0 : 0 ≤ (0.124:ℝ)*h-39 := by linarith only [deep0]
  have lower (x : Cell) (hx : x∈big) : 40 ≤ x.2 := by exact_mod_cast (mem_filter.mp hx).2
  have first := coordinate_moment_above big (a:=1/2) (b:=0.124*h) (c:=b*h) 40
    (by norm_num) deep0 (by positivity)
    (fun x hx => long x (mem_filter.mp hx).1) (fun x hx => short x (mem_filter.mp hx).1) lower
  have count : (0.124:ℝ)*h-(40:ℕ)+1 = 0.124*h-39 := by norm_num <;> ring
  rw [count] at first
  have last := coordinate_moment small (a:=1/2) (b:=39) (c:=b*h)
    (by norm_num) (by norm_num) (by positivity)
    (fun x hx => long x (mem_filter.mp hx).1) (fun x hx => by exact_mod_cast smallBound x hx)
  rw [show (1/2:ℝ)*(b*h)=b*h/2 by ring] at first last
  have g0 := (G_pos (s:=1/2) (by norm_num)).le
  have d0 := (dyad_pos (b*h/2)).le
  have d1 := (dyad_pos (-0.02775*h)).le
  have B : (∑ x∈big,selectedDiagonalAt 40 r x) ≤ 1.073*(0.124*h-39)*dyad ((b/2-0.25)*h) := by
    have point (x : Cell) (hx : x∈big) : selectedDiagonalAt 40 r x ≤ F*(0.282*dyad ((1/2:ℝ)*x.1)) := by
      rw [selectedDiagonalAt,ite_eq_left (mem_filter.mp hx).2]
      exact primary_diagonal x rad
    have total := sum_le_sum point
    simp only [←mul_sum] at total
    calc
      _ ≤ F*(0.282*((0.124*h-39)*G (1/2)*dyad (b*h/2))) := total.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left first (by norm_num)) F0)
      _ ≤ ((6.27/8)*1.4215*dyad (-h/4))*(0.282*((0.124*h-39)*3.41422*dyad (b*h/2))) := by
        gcongr
        exact G_half
      _ = ((6.27/8)*1.4215*0.282*3.41422)*(0.124*h-39)*dyad ((b/2-0.25)*h) := by
        rw [show (b/2-0.25)*h=-h/4+b*h/2 by ring,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [deep0])) (dyad_pos _).le
  have S : (∑ x∈small,selectedDiagonalAt 40 r x) ≤ 10653*dyad ((b/2-0.27775)*h) := by
    have point (x : Cell) (hx : x∈small) : selectedDiagonalAt 40 r x ≤
        F*(70*dyad (-0.02775*h)*dyad ((1/2:ℝ)*x.1)) := by
      rw [selectedDiagonalAt,ite_eq_right (mem_filter.mp hx).2]
      have L := long x (mem_filter.mp hx).1
      have J : (x.2:ℝ) ≤ 39 := by exact_mod_cast smallBound x hx
      exact shallow_diagonal x rad (by linarith only [L,J,shallowArea]) (smallBound x hx)
    have total := sum_le_sum point
    simp only [←mul_sum] at total
    have c0 : 0 ≤ 70*dyad (-0.02775*h) := by positivity
    calc
      _ ≤ F*(70*dyad (-0.02775*h)*((39+1)*G (1/2)*dyad (b*h/2))) := total.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left last c0) F0)
      _ ≤ ((6.27/8)*1.4215*dyad (-h/4))*(70*dyad (-0.02775*h)*(40*3.41422*dyad (b*h/2))) := by
        rw [show (40:ℝ)=39+1 by norm_num]
        gcongr
        exact G_half
      _ = ((6.27/8)*1.4215*70*40*3.41422)*dyad ((b/2-0.27775)*h) := by
        rw [show (b/2-0.27775)*h=(-h/4+b*h/2)+(-0.02775*h) by ring,dyad_add,dyad_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (dyad_pos _).le
  rw [←sum_filter_add_sum_filter_not T (fun x => (40:ℝ) ≤ (x.2:ℝ)) (selectedDiagonalAt 40 r)]
  exact add_le_add B S

theorem diagonal_sum {h r : ℝ} (height : 1000 ≤ h) (rad : 0.4949*dyad (h/2) ≤ r)
    (T : Finset Cell) (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4425*h)
    (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*h) :
    (∑ x∈T,selectedDiagonalAt 40 r x) ≤
      1.073*(0.124*h-39)*dyad (-0.02875*h)+10653*dyad (-0.0565*h) := by
  simpa only [show (0.4425/2-0.25:ℝ)= -0.02875 by norm_num,
    show (0.4425/2-0.27775:ℝ)= -0.0565 by norm_num] using
    diagonal_sum_at (by linarith only [height]) (by norm_num : (0:ℝ)≤0.4425)
      (by linarith only [height]) rad T long short

private def budget (h : ℝ) : ℝ :=
  91.21*(h/1000)^2*dyad (-0.02875*h)+10653*dyad (-0.0565*h)+
    978*dyad (-0.038*h)+400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h)

private def correction (h : ℝ) : ℝ := 1200*(h/1000)*dyad (-0.0575*h)

private theorem price_sum {n : ℕ} {r : ℝ} (xp : 0 < reference n) (height : 1000 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.4425*height2 n) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*height2 n)
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,priceAt 40 n r x) ≤ r*budget (height2 n) := by
  let h := height2 n
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have h₁ : 1 ≤ h/1000 := (one_le_div (by norm_num : (0:ℝ)<1000)).mpr height
  obtain ⟨P,I⟩ := other_moments xp ((by norm_num : (8:ℝ)≤1000).trans height) rad T short area
  have D := diagonal_sum height rad T long short
  have deep : 1.073*(0.124*h-39)*dyad (-0.02875*h) ≤ 91.21*(h/1000)^2*dyad (-0.02875*h) :=
    mul_le_mul_of_nonneg_right (by
      let y := h/1000
      have eq : h=1000*y := by unfold y; ring
      have y1 : 1 ≤ y := h₁
      have pay := mul_nonneg (sub_nonneg.mpr y1) (show 0 ≤ 85*y-39 by linarith only [y1])
      change 1.073*(0.124*h-39) ≤ 91.21*y^2
      nlinarith only [pay,eq,sq_nonneg y]) (dyad_pos _).le
  unfold priceAt
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [sum_add_distrib,sum_add_distrib]
  unfold budget
  linarith only [D,P,I,deep]

private theorem decay {h : ℝ} (height : 1000 ≤ h) (k : ℕ) {rate cap : ℝ}
    (slope : (k:ℝ)/1000+log 2*rate ≤ 0) (first : dyad (rate*1000) ≤ cap) :
    (h/1000)^k*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1000) height k slope).trans first

set_option maxHeartbeats 550000 in
private theorem normalized {n : ℕ} (height : 1000 ≤ height2 n) :
    (31/250:ℝ)/0.56*logReference n*(headFee n*budget (height2 n)+correction (height2 n)) ≤ 0.000337 := by
  let h := height2 n
  let y := h/1000
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1000).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have hp : h=1000*y := by unfold y; ring
  have L0 : 0 ≤ logReference n := by rw [←height2_log]; exact mul_nonneg h0 (log_nonneg (by norm_num))
  have Lcap : logReference n ≤ 693.148*y := by
    rw [←height2_log]
    have m := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold y h at *
    linarith only [m,h0]
  obtain ⟨fee0,fee⟩ := fee_growth_at (by norm_num) (by norm_num) height
  have B0 : 0 ≤ budget h := by
    unfold budget
    positivity [dyad_pos (-0.02875*h),dyad_pos (-0.0565*h),dyad_pos (-0.038*h),
      dyad_pos (-0.0484625*h),dyad_pos (-0.075*h)]
  have C0 : 0 ≤ correction h := by unfold correction; positivity [dyad_pos (-0.0575*h)]
  have D : y^4*dyad (-0.02875*h) ≤ 2.216e-9 := decay height 4 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-28.75) 2.216e-9 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have S : y^2*dyad (-0.0565*h) ≤ 1e-17 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-56.5) 1e-17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have P : y^2*dyad (-0.038*h) ≤ 3.638e-12 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-38) 3.638e-12 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have I : y^2*dyad (-0.0484625*h) ≤ 2.58e-15 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-48.4625) 2.58e-15 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have J : y^3*dyad (-0.075*h) ≤ 1/(2:ℝ)^75 := decay height 3 (by linarith only [Real.log_two_gt_d9])
    (decay_integer (m:=75) (by norm_num))
  have C : y^2*dyad (-0.0575*h) ≤ 4.91e-18 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-57.5) 4.91e-18 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  let A : ℝ := (31/250)/0.56*693.148
  calc
    _ ≤ (31/250:ℝ)/0.56*(693.148*y)*((10.647*y)*budget h+correction h) := by gcongr
    _ = A*(10.647*(91.21*(y^4*dyad (-0.02875*h))+10653*(y^2*dyad (-0.0565*h))+
        978*(y^2*dyad (-0.038*h))+400*(y^2*dyad (-0.0484625*h))+256*1000*(y^3*dyad (-0.075*h)))+
        1200*(y^2*dyad (-0.0575*h))) := by
      unfold A budget correction
      change (31/250:ℝ)/0.56*(693.148*y)*((10.647*y)*(91.21*y^2*dyad (-0.02875*h)+10653*dyad (-0.0565*h)+
        978*dyad (-0.038*h)+400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h))+
        1200*y*dyad (-0.0575*h)) = _
      have hc : 256*h=256*1000*y := by linarith only [hp]
      rw [hc]
      ring
    _ ≤ A*(10.647*(91.21*2.216e-9+10653*1e-17+978*3.638e-12+400*(2.58e-15)+256*1000*(1/(2:ℝ)^75))+
        1200*(4.91e-18)) := by gcongr
    _ ≤ _ := by norm_num [A]

theorem singleton_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) :
    |sumMean n (mainBoxes n b₀ terminal) (fun k s => headLow n A B s b₀ terminal k)| ≤ 0.000337*radiusVolume n A B := by
  let K := mainBoxes n b₀ terminal
  let T := K.filter fun k => (headShortCoordinates n b₀ terminal k).Nonempty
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
  have covered : T ⊆ OccupiedSupport.boxesAt n 0 b₀ terminal := sub.trans main_boxes_covered
  have box (k : Cell) (hk : k∈T) := OccupiedBoxGeometry.box_bounds_at logL
    (by norm_num : b₀ ≤ 0.467) choices (covered hk)
  have high (k : Cell) (hk : k∈T) : (k.1:ℝ) ≤ 0.4425*h := (box k hk).1
  have short (k : Cell) (hk : k∈T) : (k.2:ℝ) ≤ 0.124*h := actual_short_cap large (mem_filter.mp hk).2
  have area (k : Cell) (hk : k∈T) : (k.1:ℝ)+k.2 ≤ 0.55*h := (box k hk).2.2
  have long (k : Cell) (hk : k∈T) : 0 < k.1 := by
    have side := (mem_filter.mp (mem_filter.mp (sub hk)).1).2.1
    exact_mod_cast (show (0:ℝ)<k.1 by linarith only [side,height])
  have fees := fee_growth_at (by norm_num) (by norm_num) height
  have p := price_sum (by positivity : 0 < reference n) height rad T high short area
  have c := correction_sum_at (by norm_num) (by norm_num) height rad T high short
  have normPrice := normalized height
  have norm : headFee n*budget h+correction h ≤ 0.000337*(0.56/((31/250:ℝ)*L)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (31/250:ℝ)*L)).mpr
    calc
      _ = ((31/250:ℝ)/0.56*L*(headFee n*budget h+correction h))*0.56 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right normPrice (by norm_num)
  apply abs_mean_le W0
  intro s _ t _
  have mask : (∑ k∈T,headLow n A B (s+t) b₀ terminal k) = ∑ k∈K,headLow n A B (s+t) b₀ terminal k := by
    apply sum_subset sub
    intro k hk absent
    have empty : headShortCoordinates n b₀ terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun present => absent (mem_filter.mpr ⟨hk,present⟩))
    simp [headLow,empty]
  rw [←mask]
  calc
    _ ≤ ∑ k∈T,|headLow n A B (s+t) b₀ terminal k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈T,(headFee n*priceAt 40 n r k+2*dyad k.1) := sum_le_sum fun k hk =>
      head_price_point_at (by norm_num : (39:ℝ) < 40) theta hn ha hab hb height wide large (by norm_num : b₀ ≤ 0.467) choices (covered hk) (long k hk)
    _ = headFee n*(∑ k∈T,priceAt 40 n r k)+(∑ k∈T,2*dyad k.1) := by rw [sum_add_distrib,←mul_sum]
    _ ≤ headFee n*(r*budget h)+r*correction h := add_le_add (mul_le_mul_of_nonneg_left p fees.1) c
    _ = r*(headFee n*budget h+correction h) := by ring
    _ ≤ r*(0.000337*(0.56/((31/250:ℝ)*L))) := mul_le_mul_of_nonneg_left norm r0
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume (by norm_num)) r0).trans_eq
      (by unfold r radiusVolume; ring)

#print axioms diagonal_sum
#print axioms singleton_on_ray

end
end OppermannP2.PrimeSingletonAt1000
