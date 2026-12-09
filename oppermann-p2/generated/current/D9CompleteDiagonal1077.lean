import D9NonemptyIdentity1077
import CompactDiagonalTail

/-! Carry the complete sinc diagonal to the common area moment, and
charge the complement of the near-long, full-area region geometrically. -/
namespace OppermannP2.D9CompleteDiagonal1077

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad G)
open D9NonemptyIdentity1077 (boxNorm columns modeColumns)
open CompleteSincCorrelation (diagonalFactor)
open SincPhysicalDiagonal (aspect)
open WeightedAreaDiagonal (clipBound rootBound)
open private diag_product from WeightedAreaDiagonal
open private dyad_add dyad_pos dyad_order G_pos from
  OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open private clip_coefficient from CompactDiagonalScalar
open private far_clip from CompactDiagonalTail
open private dyad_bound inverse_rpow_bound from
  OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private fee_growth fee_nonneg from CompleteSincShellRay
open scoped Classical

noncomputable section

def diagonal (n : ℕ) (terminal : ℕ → ℤ) (r : ℝ) (k : Cell) : ℝ :=
  boxNorm n (2^k.1) (columns n terminal k)*diagonalFactor (2^k.1) (2^k.2) r

def coefficient (h : ℝ) : ℝ :=
  0.161*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-0.0278*h)

theorem coefficient_nonneg (h : ℝ) : 0 ≤ coefficient h := by
  have := (dyad_pos (-0.0278*h)).le
  have := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  unfold coefficient
  positivity

theorem box_norm_le {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (logp : 0 < logReference n)
    (large : 3 ≤ cutoff n) (li : 0 < k.1) :
    boxNorm n (2^k.1) (columns n terminal k) ≤ 0.822 := by
  have norm := CompleteSincShellTransport.guarded_two_mode_norm logp large li
    (columns n terminal k) (D9NonemptyIdentity1077.columns_subset n terminal k)
  simpa [boxNorm,modeColumns,add_comm] using norm

private theorem sqrt_min_cube {Q : ℝ} (q0 : 0 ≤ Q) :
    sqrt (min 1 ((2.2*Q)^3)) = min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) := by
  have c : (2.2:ℝ) = 11/5 := by norm_num
  have minimum (x : ℝ) : sqrt (min 1 x) = min (sqrt 1) (sqrt x) := by
    rcases le_total (1:ℝ) x with h|h
    · rw [min_eq_left h,min_eq_left (sqrt_le_sqrt h)]
    · rw [min_eq_right h,min_eq_right (sqrt_le_sqrt h)]
  rw [minimum,sqrt_one,sqrt_eq_rpow,c,←rpow_natCast,←rpow_mul (by positivity)]
  norm_num

/-- The per-box diagonal has exactly the old area shape with the new
coefficient. The existing area bound can therefore carry any tighter
estimate for the actual long energy. -/
theorem point_area (k : Cell) {h r i eta : ℝ} (li : 0 < k.1)
    (rad : 0.4949*dyad (h/2) ≤ r) (eta0 : 0 ≤ eta) (iLo : i ≤ (k.1:ℝ)) :
    eta*diagonalFactor (2^k.1) (2^k.2) r ≤
      0.161*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
        (dyad ((k.1:ℝ)/2)*(2*eta)*clipBound ((k.1:ℝ)+k.2) h*
          rootBound i ((k.1:ℝ)+k.2) h) := by
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let P : ℕ := 2^(k.1-1)
  let E : ℝ := 1/(4*(M:ℝ))
  let Q := aspect M N r
  have peq : 2*P=M := by
    unfold P M
    nth_rw 2 [show k.1=k.1-1+1 by omega]
    rw [pow_succ,mul_comm]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le rad
  have mp : 0 < M := by dsimp [M]; positivity
  have E1 : 4*(M:ℝ)*E=1 := by unfold E; field_simp
  have shape := diag_product P N (by dsimp [P]; positivity) (by dsimp [N]; positivity) rp
    (show 0 ≤ E by unfold E; positivity)
  dsimp only at shape
  rw [peq,E1,sqrt_one,mul_one] at shape
  have root2 : (sqrt (2:ℝ))⁻¹ = sqrt (1/2:ℝ) := by rw [sqrt_div zero_le_one,sqrt_one,one_div]
  have eq : r*diagonalFactor M N r = 0.322*WeightedAreaDiagonal.price P N r E := by
    unfold WeightedAreaDiagonal.price
    rw [peq]
    dsimp only
    rw [←sqrt_eq_rpow]
    change _ = 0.322*(r/2*(6.27*WeightedOddBlock.diagonalBase P N E*
      WeightedOddTent.cutoffRoot N (1+5*Q)*sqrt Q*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))))
    calc
      _ = 0.322*(r*(6.27/8)*sqrt (1/2:ℝ)*sqrt (M:ℝ)*(sqrt r)⁻¹)*
          WeightedOddTent.cutoffRoot N (1+5*Q)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) := by
        unfold diagonalFactor WeightedOddTent.cutoffRoot
        change r*(0.161*(6.27/(4*sqrt 2))*sqrt ((M:ℝ)/r)*_*
          sqrt (min 1 ((2.2*Q)^3))) = _
        rw [sqrt_min_cube (by unfold Q aspect; positivity),sqrt_div (Nat.cast_nonneg M)]
        rw [div_eq_mul_inv (6.27:ℝ),mul_inv (4:ℝ),root2]
        ring
      _ = _ := by
        rw [←shape]
        unfold Q aspect
        ring
  have q := WeightedAreaDiagonal.price_le k li rad (show 0 ≤ E by unfold E; positivity) iLo
  dsimp only at q
  change WeightedAreaDiagonal.price P N r E ≤ _ at q
  rw [show (↑(2^k.1:ℕ):ℝ)=(M:ℝ) from rfl,E1,sqrt_one,mul_one] at q
  apply (mul_le_mul_iff_right₀ rp).mp
  calc
    _ = eta*(r*diagonalFactor M N r) := by change r*(eta*diagonalFactor M N r) = _; ring
    _ = (0.322*eta)*WeightedAreaDiagonal.price P N r E := by rw [eq]; ring
    _ ≤ (0.322*eta)*(r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
        (dyad ((k.1:ℝ)/2)*clipBound ((k.1:ℝ)+k.2) h*rootBound i ((k.1:ℝ)+k.2) h)) :=
      mul_le_mul_of_nonneg_left q (by positivity)
    _ = _ := by ring

private theorem clip_nonneg (a h : ℝ) : 0 ≤ clipBound a h :=
  le_min zero_le_one (mul_nonneg (by positivity) (dyad_pos _).le)

theorem sum_by_area (T : Finset Cell) {h r top rootMax clipSum : ℝ}
    (rad : 0.4949*dyad (h/2) ≤ r) (eta : Cell → ℝ)
    (li : ∀ k∈T, 0 < k.1) (eta0 : ∀ k∈T, 0 ≤ eta k) (etaCap : ∀ k∈T, eta k ≤ 0.822)
    (long : ∀ k∈T, (k.1:ℝ) ≤ top)
    (rootMax0 : 0 ≤ rootMax)
    (collision : ∀ k∈T, rootBound 0 ((k.1:ℝ)+k.2) h ≤ rootMax)
    (clip : (∑ a ∈ T.image (fun k => (k.1+k.2:ℕ)),clipBound (a:ℝ) h) ≤ clipSum) :
    (∑ k ∈ T,eta k*diagonalFactor (2^k.1) (2^k.2) r) ≤
      1.644*0.161*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*
        G (1/2)*dyad (-h/4+top/2)*(clipSum*rootMax) := by
  let D := 1.644*0.161*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)
  let w (a : ℕ) := clipBound a h
  have d0 : 0 ≤ D := by
    have := (dyad_pos (-h/4)).le
    unfold D ShiftedIdentityMoments.diagonalFactor
    positivity
  have p := MonotoneAreaSum.sum_weighted_area_image T long w (fun a => clip_nonneg a h)
  calc
    _ ≤ ∑ k∈T, D*(dyad ((k.1:ℝ)/2)*w (k.1+k.2))*rootMax := by
      apply sum_le_sum
      intro k hk
      have e := point_area k (li k hk) rad (eta0 k hk) (Nat.cast_nonneg _)
      rw [←Nat.cast_add] at e
      refine e.trans ?_
      have d := (dyad_pos ((k.1:ℝ)/2)).le
      have a := clip_nonneg ((k.1+k.2:ℕ):ℝ) h
      have df : 0 ≤ ShiftedIdentityMoments.diagonalFactor 0.4949 h := by
        have := (dyad_pos (-h/4)).le
        unfold ShiftedIdentityMoments.diagonalFactor
        positivity
      have step := collision k hk
      rw [←Nat.cast_add] at step
      have F : 0 ≤ rootBound 0 ((k.1+k.2:ℕ):ℝ) h := sqrt_nonneg _
      calc
        _ ≤ 0.161*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)*
            (dyad ((k.1:ℝ)/2)*1.644*w (k.1+k.2)*rootMax) := by
          unfold w
          gcongr
          linarith only [etaCap k hk]
        _ = _ := by unfold D; ring
    _ = D*(∑ k∈T,dyad ((k.1:ℝ)/2)*w (k.1+k.2))*rootMax := by rw [mul_sum,sum_mul]
    _ ≤ D*(G (1/2)*dyad (top/2)*clipSum)*rootMax := by
      have c0 := (mul_pos (G_pos (by norm_num : (0:ℝ)<1/2)) (dyad_pos (top/2))).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (p.trans (mul_le_mul_of_nonneg_left clip c0)) d0) rootMax0
    _ = _ := by unfold D ShiftedIdentityMoments.diagonalFactor; rw [dyad_add]; ring

private theorem far_root {h a : ℝ} (height : 1077 ≤ h) (area : a ≤ 0.55*h) :
    rootBound 0 a h ≤ 4.82*(h/1077) := by
  let y := h/1077
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have hp : 0 < h := (by norm_num : (0:ℝ)<1077).trans_le height
  have m : max 0 (a-h/2) ≤ 0.05*h := max_le (by positivity) (by linarith only [area])
  have p := (mul_le_mul_of_nonneg_right m (log_nonneg (by norm_num))).trans
    (mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : 0 ≤ 0.05*h))
  have yl : y ≤ y^2 := by nlinarith only [mul_nonneg (zero_le_one.trans y1) (sub_nonneg.mpr y1)]
  have rad : 3.8+0.481*min ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2) ≤ (4.82*y)^2 := by
    have m := min_le_right ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2)
    unfold y at y1 yl ⊢
    nlinarith only [m,p,y1,yl]
  unfold rootBound
  exact (sqrt_le_sqrt rad).trans_eq (sqrt_sq (by unfold y; positivity))

private theorem shallow_root {h a : ℝ} (height : 1077 ≤ h) (area : a ≤ 0.49*h) :
    rootBound 0 a h ≤ 2.27 := by
  have m : max 0 (a-h/2) = 0 := max_eq_left (by linarith only [area,height])
  unfold rootBound
  rw [m,zero_mul,add_zero]
  exact (sqrt_le_iff).2 ⟨by norm_num,by linarith only [min_le_right ((a-0)*log 2) (2.81:ℝ)]⟩

theorem far_area {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (li : ∀ k∈T, 0 < k.1)
    (long : ∀ k∈T, (k.1:ℝ) ≤ 0.4444*height2 n-16)
    (area : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n) :
    (∑ k∈T,diagonal n terminal r k) ≤
      1.644*coefficient (height2 n)*(1.119*(height2 n/1077)^2) := by
  let h := height2 n
  let A := T.image (fun k => k.1+k.2)
  let eta (k : Cell) := boxNorm n (2^k.1) (columns n terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<1077).trans_le height
  have y1 : 1 ≤ h/1077 := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have logp : 0 < logReference n := by rw [←height2_log]; positivity
  have aBound (a : ℕ) (ha : a ∈ A) : (a:ℝ) ≤ h/2-3+(0.05*h+3) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    push_cast
    linarith only [area k hk]
  have geo := HeadTailDiagonal.sum_clipped A (by norm_num : (0:ℝ)<3/2)
    (by positivity : 0 ≤ 0.05*h+3) aBound
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 59.39693*(h/1077) := by
    refine ((sum_le_sum (fun (a : ℕ) (_ : a∈A) => far_clip (a:=a) (h:=h))).trans geo).trans ?_
    linarith only [g,y1]
  have full := sum_by_area T radius eta li (fun _ _ => by unfold eta boxNorm; positivity)
    (fun k hk => box_norm_le logp large (li k hk)) long (by positivity : 0 ≤ 4.82*(h/1077))
    (fun k hk => far_root height (area k hk)) clip
  have eq : -h/4+(0.4444*h-16)/2 = -0.0278*h+(-8) := by ring
  have small : dyad (-8:ℝ) = 1/256 := by
    unfold dyad
    rw [show (-8:ℝ)=((-8:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  rw [eq,dyad_add,small] at full
  refine full.trans ?_
  calc
    _ = 1.644*coefficient h*((1/256)*(59.39693*(h/1077)*(4.82*(h/1077)))) := by unfold coefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (h/1077)])
      (mul_nonneg (by norm_num) (coefficient_nonneg h))

theorem shallow_area {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (li : ∀ k∈T, 0 < k.1)
    (long : ∀ k∈T, (k.1:ℝ) ≤ 0.4444*height2 n)
    (area : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.49*height2 n) :
    (∑ k∈T,diagonal n terminal r k) ≤
      1.644*coefficient (height2 n)*0.00046 := by
  let h := height2 n
  let A := T.image (fun k => k.1+k.2)
  let eta (k : Cell) := boxNorm n (2^k.1) (columns n terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<1077).trans_le height
  have logp : 0 < logReference n := by rw [←height2_log]; positivity
  have aTop (a : ℕ) (ha : a ∈ A) : (3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2)) ≤ -0.015*h := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    push_cast
    linarith only [area k hk]
  have geo := geometric_from_top A (by norm_num : (0:ℝ)<3/2) aTop
  have clipPoint (a : ℕ) : clipBound (a:ℝ) h ≤ 9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := by
    unfold clipBound
    rw [show (3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))=(3/2:ℝ)*((a:ℝ)-h/2) by ring]
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right clip_coefficient (dyad_pos _).le)
  have dy : dyad (-0.015*h) ≤ 0.00001371 := by
    refine (dyad_order (show -0.015*h ≤ -16.155 by linarith only [height])).trans ?_
    exact dyad_bound (-16.155) 0.00001371 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 9.38*(1.54693*0.00001371) := by
    calc
      _ ≤ ∑ a∈A,9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := sum_le_sum fun a _ => clipPoint a
      _ ≤ 9.38*(G (3/2)*dyad (-0.015*h)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left geo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul g dy (dyad_pos _).le (by norm_num)) (by norm_num)
  have full := sum_by_area T radius eta li (fun _ _ => by unfold eta boxNorm; positivity)
    (fun k hk => box_norm_le logp large (li k hk)) long (by norm_num : (0:ℝ)≤2.27)
    (fun k hk => shallow_root height (area k hk)) clip
  rw [show -h/4+0.4444*h/2 = -0.0278*h by ring] at full
  refine full.trans ?_
  calc
    _ = 1.644*coefficient h*(9.38*(1.54693*0.00001371)*2.27) := by unfold coefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (by norm_num) (coefficient_nonneg h))

theorem normalized_coefficient {n : ℕ} (height : 1077 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*CompleteSincShellRay.fee n*
      coefficient (height2 n)*(height2 n/1077)^2 ≤ 0.00008778 := by
  let h := height2 n
  let y := h/1077
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1077).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have Lcap : logReference n ≤ 746.52*y := by
    rw [←height2_log]
    change h*log 2 ≤ _
    have q := mul_le_mul_of_nonneg_right log_two_lt_d9.le h0
    unfold y
    linarith only [q,h0]
  have C0 : 0 ≤ CompleteSincShellRay.fee n := fee_nonneg n
  have F := fee_growth height
  have root : sqrt (1/2:ℝ) ≤ 0.707106782 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have radius : (0.4949:ℝ)^(-(1/2):ℝ) ≤ 1.422 := by
    simpa only [Nat.cast_one,Nat.cast_ofNat,neg_div] using
      inverse_rpow_bound (x:=0.4949) (u:=1.422) (m:=1) (n:=2)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have half : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have half0 := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  have decay : y^6*dyad (-0.0278*h) ≤ dyad (-0.0278*1077) := by
    apply FeeWeightedInverse.anchored (by norm_num) height
    linarith only [log_two_gt_d9]
  have anchor : dyad (-0.0278*1077) ≤ 0.0000000009706 := by
    rw [show (-0.0278:ℝ)*1077 = -29.9406 by norm_num]
    exact dyad_bound (-29.9406) 0.0000000009706 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let K : ℝ := (31/250)/0.56*746.52*(1.644*5.441*11.882^2)*0.161*(6.27/8)*
    0.707106782*1.422*3.41422
  have part : coefficient h ≤ 0.161*(6.27/8)*0.707106782*1.422*3.41422*dyad (-0.0278*h) := by
    unfold coefficient
    have := (dyad_pos (-0.0278*h)).le
    gcongr
  calc
    _ ≤ ((31/250:ℝ)/0.56)*(746.52*y)*((1.644*5.441*11.882^2)*y^3)*
        (0.161*(6.27/8)*0.707106782*1.422*3.41422*dyad (-0.0278*h))*y^2 := by
      have := coefficient_nonneg h
      gcongr
    _ = K*(y^6*dyad (-0.0278*h)) := by unfold K; ring
    _ ≤ K*0.0000000009706 := mul_le_mul_of_nonneg_left (decay.trans anchor) (by unfold K; positivity)
    _ ≤ _ := by unfold K; norm_num

#print axioms point_area
#print axioms far_area
#print axioms shallow_area
#print axioms normalized_coefficient
#print axioms sum_by_area

end
end OppermannP2.D9CompleteDiagonal1077
