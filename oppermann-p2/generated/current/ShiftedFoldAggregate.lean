import ShiftedFoldKernel
import ShiftedFoldMoments
import ShiftedIdentityMoments
import Batteries.Tactic.OpenPrivate

/-! Nonidentity low-tail folds in the same scalar normalization as
the identity and head-only payments. -/
namespace OppermannP2.ShiftedFoldAggregate

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime (quotientBase)
open ShiftedFoldKernel ShiftedFoldMoments
open TailHeight (height2)
open OccupiedSupport (boxes)
open HeadTailLowScalar (foldedWidth diagonalRoot positiveFoldTail inverseFoldTail)
open ShiftedIdentityMoments (positiveMoment)
open HeadTailWindowMoment (windowMoment)
open PrefixCrossedMomentsAudit (dyad)
open private cast_axis dyad_rpow dyad_inv dyad_add dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private fourth2048 from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

private abbrev lambda : ℝ := 0.4949

def diagonalMultiplier (h : ℝ) : ℝ := (6.27/8)*(h*log 2)*lambda^(-1/2:ℝ)

def positiveMultiplier (h : ℝ) : ℝ := (24.6*(h*log 2))*sqrt 2*lambda^(-5/4:ℝ)

def inverseMultiplier (h : ℝ) : ℝ := (30.4/lambda)*(h*log 2)

def inverseMoment (rho : ℝ) (k : Cell) : ℝ := rho*dyad ((5/4:ℝ)*k.1+1.5*k.2)

private theorem radius_reciprocal {h r p : ℝ} (rp : lambda*dyad (h/2) ≤ r) (pp : 0 ≤ p) :
    (r^p)⁻¹ ≤ lambda^(-p)*dyad (-p*h/2) := by
  have base0 : 0 < lambda*dyad (h/2) := mul_pos (by norm_num) (dyad_pos _)
  have hpow := inv_anti₀ (rpow_pos_of_pos base0 p) (rpow_le_rpow base0.le rp pp)
  rw [mul_rpow (by norm_num) (dyad_pos (h/2)).le, mul_inv_rev,
    dyad_rpow, dyad_inv, ←rpow_neg (by norm_num : 0 ≤ lambda), mul_comm] at hpow
  rw [show -(h/2*p) = -p*h/2 by ring] at hpow
  exact hpow

private theorem determinant_constants : sqrt (32*sqrt (2:ℝ)) = (2048:ℝ)^(1/4:ℝ) ∧
    sqrt (16*sqrt (8:ℝ)) = (2048:ℝ)^(1/4:ℝ) := by
  have twice : sqrt (sqrt (2048:ℝ)) = (2048:ℝ)^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (by norm_num : (0:ℝ)≤2048)]
    norm_num
  have p : sqrt (2048:ℝ) = 32*sqrt 2 := by
    rw [show (2048:ℝ)=32^2*2 by norm_num, sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤32)]
  have u : sqrt (2048:ℝ) = 16*sqrt 8 := by
    rw [show (2048:ℝ)=16^2*8 by norm_num,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤16)]
  exact ⟨by rwa [p] at twice, by rwa [u] at twice⟩

private theorem reference_dyad {n : ℕ} (xp : 0 < reference n) {h : ℝ}
    (scale : logReference n = h*log 2) : reference n = dyad h := by
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,←scale]
  exact (exp_log xp).symm

private theorem half_reference {n : ℕ} (xp : 0 < reference n) {h : ℝ}
    (scale : logReference n = h*log 2) :
    (reference n/2)^(1/4:ℝ) = dyad (h/4)*dyad (-1/4) := by
  rw [reference_dyad xp scale, div_rpow (dyad_pos _).le (by norm_num),
    dyad_rpow,div_eq_mul_inv,show (2:ℝ)^(1/4:ℝ)=dyad (1/4) from rfl,dyad_inv]
  congr 2 <;> ring

private theorem pow_axes (k : Cell) (a b : ℝ) :
    (((2^k.1:ℕ):ℝ)^a)*(((2^k.2:ℕ):ℝ)^b) = dyad (a*k.1+b*k.2) := by
  rw [cast_axis,cast_axis,dyad_rpow,dyad_rpow,←dyad_add]
  congr 1
  ring

theorem positive_multiplier_eq (h : ℝ) : h*log 2/4*24.6*(2048:ℝ)^(1/4:ℝ)*dyad (-1/4)*
    (0.4949:ℝ)^(-5/4:ℝ) = positiveMultiplier h := by
  have q : (2048:ℝ)^(1/4:ℝ)*dyad (-1/4) = 4*sqrt 2 := by
    rw [fourth2048]
    unfold dyad
    rw [←rpow_add (by norm_num : (0:ℝ)<2),show (11/4+ -1/4:ℝ)=2+1/2 by norm_num,
      rpow_add (by norm_num : (0:ℝ)<2),rpow_two,sqrt_eq_rpow]
    norm_num
  calc
    _ = (h*log 2/4*24.6)*((2048:ℝ)^(1/4:ℝ)*dyad (-1/4))*(0.4949:ℝ)^(-5/4:ℝ) := by ring
    _ = _ := by rw [q,positiveMultiplier]; unfold lambda; ring

theorem inverse_multiplier_eq (h : ℝ) : h*log 2/4*15.2*(2048:ℝ)^(1/4:ℝ)*dyad (1/4)/0.4949 =
    inverseMultiplier h := by
  have q : (2048:ℝ)^(1/4:ℝ)*dyad (1/4) = 8 := by
    rw [fourth2048]
    unfold dyad
    rw [←rpow_add (by norm_num : (0:ℝ)<2),show (11/4+1/4:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  calc
    _ = (h*log 2/4*15.2)*((2048:ℝ)^(1/4:ℝ)*dyad (1/4))/0.4949 := by ring
    _ = _ := by rw [q,inverseMultiplier]; unfold lambda; ring


theorem point_price {n A B e : ℕ} {h rho : ℝ} (k : Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (scale : logReference n = h*log 2) (rho0 : 0 ≤ rho) (ep : 0 < e)
    (em : e ≤ 2*2^k.1) (en : e ≤ 2*2^k.2)
    (radius : lambda*dyad (h/2) ≤ (halfRadius (B-A):ℝ)) :
    let r : ℝ := halfRadius (B-A)
    ShiftedFoldTensor.quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) rho ≤
      (r/logReference n)*(
        (3.464102*diagonalMultiplier h*dyad (-h/4))*((e:ℝ)^(-(3/2):ℝ)*diagonalWeight r k) +
        (10.392306*positiveMultiplier h*dyad (-3*h/8))*((e:ℝ)^(-(3/2):ℝ)*positiveMoment rho k) +
        (41.03246*inverseMultiplier h*dyad (-3*h/4))*((e:ℝ)^(-(9/4):ℝ)*inverseMoment rho k)) := by
  intro r
  let X := reference n/2
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let L := logReference n
  let Ed := (e:ℝ)^(-(3/2):ℝ)
  let Eu := (e:ℝ)^(-(9/4):ℝ)
  have mp : 0 < M := by unfold M; positivity
  have np : 0 < N := by unfold N; positivity
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le radius
  have lp : 0 < L := by unfold L; linarith only [height]
  have xp' : 0 < X := by unfold X; positivity
  have ep' : (0:ℝ) < e := Nat.cast_pos.mpr ep
  have root3 : 2*sqrt (3:ℝ) ≤ 3.464102 := by
    rw [sqrt_eq_rpow]
    exact HeadTailLowScalar.folded_quotient_caps.1
  have d0 : 0 ≤ diagonalWeight r k := by
    have A := (dyad_pos ((1/2:ℝ)*k.1)).le
    have D := (dyad_pos ((k.1:ℝ)+k.2)).le
    unfold diagonalWeight HeadTailDiagonal.clip
    positivity
  have P0 : 0 ≤ positiveMoment rho k := mul_nonneg rho0 (dyad_pos _).le
  have U0 : 0 ≤ inverseMoment rho k := mul_nonneg rho0 (dyad_pos _).le
  have Ed0 : 0 ≤ Ed := rpow_nonneg ep'.le _
  have Eu0 : 0 ≤ Eu := rpow_nonneg ep'.le _
  have pAxes : ((M:ℝ)^(1/2:ℝ))*(N:ℝ)=dyad ((1/2:ℝ)*k.1+k.2) := by
    simpa only [rpow_one,one_mul] using pow_axes k (1/2) 1
  have uAxes : ((M:ℝ)^(5/4:ℝ))*((N:ℝ)^(3/2:ℝ))=dyad ((5/4:ℝ)*k.1+1.5*k.2) := by
    simpa only [show (1.5:ℝ)=3/2 by norm_num] using pow_axes k (5/4) 1.5
  have hN : 2*(4+log (N:ℝ)/2)=8+(k.2:ℝ)*log 2 := by
    unfold N
    push_cast
    rw [log_pow]
    ring
  have rr : sqrt ((M:ℝ)/r)=dyad ((1/2:ℝ)*k.1)*(r^(1/2:ℝ))⁻¹ := by
    rw [sqrt_div (Nat.cast_nonneg _),sqrt_eq_rpow (M:ℝ),sqrt_eq_rpow r,div_eq_mul_inv]
    unfold M
    rw [cast_axis,dyad_rpow,mul_comm (k.1:ℝ)]
  have cb : min 1 ((45*(M:ℝ)*N/r)^(3/2:ℝ))=HeadTailDiagonal.clip (3/2) 45 r k := by
    unfold HeadTailDiagonal.clip M N
    rw [cast_axis,cast_axis,dyad_add]
    congr 2
    ring
  have dp : (r/2)*diagTerm e r M N ≤
      (r/L)*((3.464102*diagonalMultiplier h*dyad (-h/4))*(Ed*diagonalWeight r k)) := by
    have cr := radius_reciprocal radius (p:=1/2) (by norm_num)
    have root :=
      mul_le_mul_of_nonneg_right root3 (show 0 ≤ diagonalMultiplier h*dyad (-h/4)*(Ed*diagonalWeight r k) by
        have A := (dyad_pos (-h/4)).le
        unfold diagonalMultiplier
        rw [←scale]
        positivity)
    calc
      _ = ((r*(6.27/4))*sqrt 3*Ed*diagonalWeight r k)*(r^(1/2:ℝ))⁻¹ := by
        unfold diagTerm diagonalWeight Ed
        rw [hN,rr,cb]
        ring
      _ ≤ ((r*(6.27/4))*sqrt 3*Ed*diagonalWeight r k)*(lambda^(-(1/2):ℝ)*dyad (-(1/2:ℝ)*h/2)) :=
        mul_le_mul_of_nonneg_left cr (by positivity)
      _ = (r/L)*((2*sqrt 3)*(diagonalMultiplier h*dyad (-h/4)*(Ed*diagonalWeight r k))) := by
        rw [show -(1/2:ℝ)*h/2 = -h/4 by ring]
        unfold diagonalMultiplier L
        rw [←scale]
        field_simp [lp.ne']
        ring
      _ ≤ _ := by
        have b := mul_le_mul_of_nonneg_left root (div_nonneg rp.le lp.le)
        convert b using 1 <;> ring
  have pp : (r/2)*posTerm e X r M N rho ≤
      (r/L)*((10.392306*positiveMultiplier h*dyad (-3*h/8))*(Ed*positiveMoment rho k)) := by
    have cr := radius_reciprocal radius (p:=5/4) (by norm_num)
    have q0 : 0 ≤ positiveMultiplier h := by
      unfold positiveMultiplier
      rw [←scale]
      positivity
    have root := mul_le_mul_of_nonneg_right HeadTailLowScalar.folded_quotient_caps.2.1
      (mul_nonneg (mul_nonneg q0 (dyad_pos (-3*h/8)).le) (mul_nonneg Ed0 P0))
    calc
      _ = (r*(24.6/2)*(2048:ℝ)^(1/4:ℝ)*3^(3/2:ℝ)*Ed*dyad (h/4)*dyad (-1/4)*positiveMoment rho k) *
          (r^(5/4:ℝ))⁻¹ := by
        unfold posTerm PrefixFoldPrice.mono positiveMoment Ed
        rw [rpow_one,rpow_neg rp.le,determinant_constants.1,←pAxes]
        have H : X^(1/4:ℝ)=dyad (h/4)*dyad (-1/4) := half_reference xp scale
        rw [H]
        ring
      _ ≤ (r*(24.6/2)*(2048:ℝ)^(1/4:ℝ)*3^(3/2:ℝ)*Ed*dyad (h/4)*dyad (-1/4)*positiveMoment rho k) *
          (lambda^(-(5/4):ℝ)*dyad (-(5/4:ℝ)*h/2)) :=
        mul_le_mul_of_nonneg_left cr (by
          have b := (dyad_pos (h/4)).le
          have c := (dyad_pos (-1/4)).le
          positivity)
      _ = (r/L)*((2*(3:ℝ)^(3/2:ℝ))*(positiveMultiplier h*dyad (-3*h/8)*(Ed*positiveMoment rho k))) := by
        have mulEq : h*log 2/4*24.6*(2048:ℝ)^(1/4:ℝ)*dyad (-1/4)*lambda^(-5/4:ℝ) =
            positiveMultiplier h := positive_multiplier_eq h
        rw [←mulEq,←scale]
        have w : dyad (h/4)*dyad (-(5/4:ℝ)*h/2)=dyad (-3*h/8) := by
          rw [←dyad_add,show h/4+ -(5/4:ℝ)*h/2 = -3*h/8 by ring]
        rw [←w]
        unfold L
        field_simp [lp.ne']
        ring
      _ ≤ _ := by
        have b := mul_le_mul_of_nonneg_left root (div_nonneg rp.le lp.le)
        convert b using 1 <;> ring
  have uu : (r/2)*invTerm e X r M N rho ≤
      (r/L)*((41.03246*inverseMultiplier h*dyad (-3*h/4))*(Eu*inverseMoment rho k)) := by
    have cr := radius_reciprocal radius (p:=1) (by norm_num)
    rw [rpow_one,neg_one_mul] at cr
    have q0 : 0 ≤ inverseMultiplier h := by
      unfold inverseMultiplier
      rw [←scale]
      positivity
    have root := mul_le_mul_of_nonneg_right HeadTailLowScalar.folded_quotient_caps.2.2
      (mul_nonneg (mul_nonneg q0 (dyad_pos (-3*h/4)).le) (mul_nonneg Eu0 U0))
    calc
      _ = (r*(15.2/2)*(2048:ℝ)^(1/4:ℝ)*3^(11/4:ℝ)*Eu*dyad (-h/4)*dyad (1/4)*inverseMoment rho k)*r⁻¹ := by
        unfold invTerm PrefixFoldPrice.mono inverseMoment Eu
        rw [rpow_neg rp.le,rpow_one,show (-1/4:ℝ)=-(1/4) by ring,rpow_neg xp'.le,
          determinant_constants.2,←uAxes]
        have H : X^(1/4:ℝ)=dyad (h/4)*dyad (-1/4) := half_reference xp scale
        rw [H,mul_inv_rev,dyad_inv,dyad_inv,show -(-1/4:ℝ)=1/4 by ring,show -(h/4) = -h/4 by ring]
        ring
      _ ≤ (r*(15.2/2)*(2048:ℝ)^(1/4:ℝ)*3^(11/4:ℝ)*Eu*dyad (-h/4)*dyad (1/4)*inverseMoment rho k)*
          (lambda^(-1:ℝ)*dyad (-h/2)) := mul_le_mul_of_nonneg_left cr (by
            have b := (dyad_pos (-h/4)).le
            have c := (dyad_pos (1/4)).le
            positivity)
      _ = (r/L)*((2*(3:ℝ)^(11/4:ℝ))*(inverseMultiplier h*dyad (-3*h/4)*(Eu*inverseMoment rho k))) := by
        have mulEq : h*log 2/4*15.2*(2048:ℝ)^(1/4:ℝ)*dyad (1/4)/lambda =
            inverseMultiplier h := inverse_multiplier_eq h
        rw [←mulEq,←scale,rpow_neg (by norm_num : 0 ≤ lambda),rpow_one]
        have w : dyad (-h/4)*dyad (-h/2)=dyad (-3*h/4) := by
          rw [←dyad_add,show -h/4+ -h/2 = -3*h/4 by ring]
        rw [←w]
        unfold L
        field_simp [lp.ne']
        ring
      _ ≤ _ := by
        have b := mul_le_mul_of_nonneg_left root (div_nonneg rp.le lp.le)
        convert b using 1 <;> ring
  have raw := quotient_price_bound n A B e M N rho0 ep mp np em en xp (Nat.cast_pos.mp rp)
  refine raw.trans ?_
  dsimp only at raw ⊢
  change (r/2)*(diagTerm (e:ℝ) r M N + invTerm (e:ℝ) X r M N rho + posTerm (e:ℝ) X r M N rho) ≤ _
  rw [mul_add,mul_add]
  exact (add_le_add (add_le_add dp uu) pp).trans_eq (by unfold Ed Eu L; ring)

/-- The three nonidentity tail coefficients appearing in `lowScalar`,
before the common tail transport fee. -/
def foldedTailBody (h : ℝ) : ℝ :=
  ((3.464102*0.032)*(3.41422*(diagonalMultiplier h*diagonalRoot h)*foldedWidth h))*
    dyad (-0.02705*h) +
  ((3.41422*10.392306)*positiveMultiplier h*
    ((3*0.032)*windowMoment (1/2) 0.1041 0.0132 h 0.0005+(3*3.41422)*positiveFoldTail h))*
    dyad (-0.021925*h) +
  ((1.72548*41.03246)*inverseMultiplier h*
    ((3*0.000026)*windowMoment (1/4) 0.1041 0.016 h 0.0005+(2*6.2853)*inverseFoldTail h))*
    dyad (-0.0234625*h)

theorem nonidentity_fee (e : ℕ) {J : ℝ} (h : e≠1) (J0 : 0 ≤ J) :
    1.644*HeadTailBoxKernel.tailFee e J ≤ 3.288*(J*(2*J+1)) := by
  unfold HeadTailBoxKernel.tailFee
  rw [ite_eq_right h]
  nlinarith only [J0]

/-- Sum the actual quotient prices at their physical box scales.
The folded axes need only be active on the supplied sets `T e`. -/
theorem sum_quotient_prices {n A B : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ)
    (T : ℕ → Finset Cell) (rho : ℕ → Cell → ℝ)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (wheel : ∀ e∈E,4001 ≤ e)
    (included : ∀ e∈E,T e⊆boxes n 0 terminal)
    (limits : ∀ e∈E,∀ k∈T e,e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2)
    (rho0 : ∀ e∈E,∀ k∈T e,0 ≤ rho e k)
    (dom : ∀ e∈E,∀ k∈T e,rho e k ≤ foldedDensity n terminal e k.2)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ e∈E,∑ k∈T e,ShiftedFoldTensor.quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (rho e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*foldedTailBody (height2 n) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let L := logReference n
  let d := 3.464102*diagonalMultiplier h*dyad (-h/4)
  let p := 10.392306*positiveMultiplier h*dyad (-3*h/8)
  let u := 41.03246*inverseMultiplier h*dyad (-3*h/4)
  let D (e : ℕ) (k : Cell) := (e:ℝ)^(-(3/2):ℝ)*diagonalWeight r k
  let P (e : ℕ) (k : Cell) := (e:ℝ)^(-(3/2):ℝ)*positiveMoment (rho e k) k
  let U (e : ℕ) (k : Cell) := (e:ℝ)^(-(9/4):ℝ)*inverseMoment (rho e k) k
  have L0 : 0 < L := by unfold L; linarith only [height]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le radius
  have scale : logReference n=h*log 2 := by
    unfold h height2
    rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have positive_scale : 0 ≤ r/L := div_nonneg rp.le L0.le
  have d0 : 0 ≤ d := by
    unfold d diagonalMultiplier
    rw [←scale]
    have f := (dyad_pos (-h/4)).le
    positivity
  have p0 : 0 ≤ p := by
    unfold p positiveMultiplier
    rw [←scale]
    have f := (dyad_pos (-3*h/8)).le
    positivity
  have u0 : 0 ≤ u := by
    unfold u inverseMultiplier
    rw [←scale]
    have f := (dyad_pos (-3*h/4)).le
    positivity
  have inside (e : ℕ) (he : e∈E) (k : Cell) (hk : k∈T e) :
      ShiftedFoldTensor.quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (rho e k) ≤
        (r/L)*(d*D e k+p*P e k+u*U e k) :=
    point_price k xp height scale (rho0 e he k hk) ((by decide : 0 < 4001).trans_le (wheel e he))
      (limits e he k hk).1 (limits e he k hk).2 radius
  have outside := sum_le_sum (fun e he => sum_le_sum (fun k hk => inside e he k hk))
  apply outside.trans
  simp only [sum_add_distrib,←mul_sum]
  have eD (e : ℕ) : (∑ k∈T e,D e k) = (e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,diagonalWeight r k := by
    unfold D
    rw [mul_sum]
  have eP (e : ℕ) : (∑ k∈T e,P e k) =
      (e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,rho e k*dyad ((1/2:ℝ)*k.1+k.2) := by
    unfold P positiveMoment
    rw [mul_sum]
  have eU (e : ℕ) : (∑ k∈T e,U e k) =
      (e:ℝ)^(-(9/4):ℝ)*∑ k∈T e,rho e k*dyad ((5/4:ℝ)*k.1+(3/2:ℝ)*k.2) := by
    unfold U inverseMoment
    rw [mul_sum,show (1.5:ℝ)=3/2 by norm_num]
  simp only [eD,eP,eU]
  have dd := mul_le_mul_of_nonneg_left (diagonal_sum E T xp height choices wheel included radius) d0
  have pp := mul_le_mul_of_nonneg_left (positive_sum E T xp height choices theta wheel included dom) p0
  have uu := mul_le_mul_of_nonneg_left (inverse_sum E T xp height choices theta wheel included dom) u0
  have sums := add_le_add (add_le_add dd pp) uu
  have rateD : dyad (-h/4)*dyad (0.22295*h)=dyad (-0.02705*h) := by
    rw [←dyad_add,show -h/4+0.22295*h= -0.02705*h by ring]
  have rateP : dyad (-3*h/8)*dyad (0.353075*h)=dyad (-0.021925*h) := by
    rw [←dyad_add,show -3*h/8+0.353075*h= -0.021925*h by ring]
  have rateU : dyad (-3*h/4)*dyad (0.7265375*h)=dyad (-0.0234625*h) := by
    rw [←dyad_add,show -3*h/4+0.7265375*h= -0.0234625*h by ring]
  apply mul_le_mul_of_nonneg_left (sums.trans_eq ?_) positive_scale
  unfold d p u foldedTailBody
  rw [←rateD,←rateP,←rateU]
  ring

end

end OppermannP2.ShiftedFoldAggregate

#print axioms OppermannP2.ShiftedFoldAggregate.point_price

#print axioms OppermannP2.ShiftedFoldAggregate.sum_quotient_prices
