import OppermannP2.HalfTerminalQuadraticCenteredCost
import OppermannP2.HalfTerminalQuadraticSharedMoments

/-! A shared proof of the centered Abel charge for translated fee arrays. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.Elementary LegendreP2.FiniteTriangle

set_option Elab.async false
set_option maxRecDepth 18000

private theorem up_le_div_add_one (a b : ℕ) (positive : 0<b) :
    (up a b:ℝ) ≤ (a:ℝ)/b+1 := by
  have natBound : up a b*b≤a+b :=
    (Nat.div_mul_le_self (a+b-1) b).trans (Nat.sub_le _ _)
  have realBound : (up a b:ℝ)*b≤(a:ℝ)+b := by exact_mod_cast natBound
  have p : (0:ℝ)<b := by exact_mod_cast positive
  have bound := (le_div_iff₀ p).mpr realBound
  simpa only [add_div,div_self p.ne'] using bound

private theorem up_product_le (a c b : ℕ) (positive : 0<b) :
    (up (a*c) b:ℝ) ≤ (a:ℝ)*(c/(b:ℝ))+1 := by
  simpa only [Nat.cast_mul,mul_div_assoc] using up_le_div_add_one (a*c) b positive

private theorem up_sub_le (u v Y : ℕ) (positive : 0<Y) :
    (↑(up u Y-up v Y):ℝ) ≤ (↑(u-v):ℝ)/Y+1 := by
  have order : (u:ℝ)-v ≤ (↑(u-v):ℝ) := by
    rcases le_total v u with left | right
    · rw [Nat.cast_sub left]
    · rw [Nat.sub_eq_zero_of_le right,Nat.cast_zero]
      exact sub_nonpos.mpr (by exact_mod_cast right)
  have divide : (u:ℝ)/Y-(v:ℝ)/Y ≤ (↑(u-v):ℝ)/Y := by
    rw [←sub_div]
    exact div_le_div_of_nonneg_right order (by positivity)
  rcases le_total (up v Y) (up u Y) with left | right
  · rw [Nat.cast_sub left]
    linarith only [up_le_div_add_one u Y positive, up_real v Y positive, divide]
  · rw [Nat.sub_eq_zero_of_le right,Nat.cast_zero]
    positivity

private theorem increment_le_inv {k : ℕ} (positive : 0<k) :
    (incNumerator k:ℝ)/incDenominator k ≤ 1/(k:ℝ) := by
  have cast : (1:ℝ)≤k := by exact_mod_cast positive
  have sub : 3*k≤6*k*k := by
    calc
      3*k ≤ 6*k := by omega
      _ = (6*k)*1 := (Nat.mul_one _).symm
      _ ≤ (6*k)*k := Nat.mul_le_mul_left _ positive
  unfold incNumerator incDenominator
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_add,Nat.cast_sub sub]
  push_cast
  nlinarith only [mul_nonneg (show (0:ℝ)≤k by positivity) (show 0≤3*(k:ℝ)-2 by linarith)]

private theorem increment_le_inv_sub_square {k : ℕ} (large : 3334≤k) :
    (incNumerator k:ℝ)/incDenominator k ≤ 1/(k:ℝ)-(4999/10000:ℝ)/(k:ℝ)^2 := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have size : (3334:ℝ)≤k := by exact_mod_cast large
  have sub : 3*k≤6*k*k := (show 3*k≤6*k by omega).trans
    ((Nat.mul_one _).symm.trans_le (Nat.mul_le_mul_left _ (show 1≤k by omega)))
  unfold incNumerator incDenominator
  rw [Nat.cast_add,Nat.cast_sub sub]
  push_cast
  field_simp [kp.ne']
  nlinarith only [size]

private theorem centeredFee_le_raw_of_multiplier {k u v Y ticks : ℕ} {factor : ℝ} (denom : 0<Y)
    (positive : 0<k) (increment : (incNumerator k:ℝ)/incDenominator k ≤ factor)
    (tickBound : centeredUpperTicks (k+1)≤ticks) :
    (centeredFee k (up u Y) (up v Y):ℝ) ≤
      ((u:ℝ)/Y+1)*factor + ((↑(u-v):ℝ)/Y+1)*(ticks/(centeredPrecision:ℝ)) +
      ((↑(v-u):ℝ)/Y+1)/12001+3 := by
  let f := up u Y
  let g := up v Y
  have principal : (up (f*incNumerator k) (incDenominator k):ℝ) ≤ ((u:ℝ)/Y+1)*factor+1 := by
    refine (up_product_le f (incNumerator k) (incDenominator k) (by unfold incDenominator; positivity)).trans ?_
    apply add_le_add_left
    exact mul_le_mul (up_le_div_add_one u Y denom) increment
      (by positivity) (by positivity)
  have rising : (up ((f-g)*centeredUpperTicks (k+1)) centeredPrecision:ℝ) ≤
      ((↑(u-v):ℝ)/Y+1)*(ticks/(centeredPrecision:ℝ))+1 := by
    refine (up_product_le (f-g) (centeredUpperTicks (k+1)) centeredPrecision (by decide)).trans ?_
    apply add_le_add_left
    exact mul_le_mul (up_sub_le u v Y denom) (div_le_div_of_nonneg_right (by exact_mod_cast tickBound)
      (by positivity)) (by positivity) (by positivity)
  have falling : (up (g-f) 12001:ℝ) ≤ ((↑(v-u):ℝ)/Y+1)/12001+1 := by
    refine (up_le_div_add_one (g-f) 12001 (by decide)).trans ?_
    exact add_le_add_left (div_le_div_of_nonneg_right (up_sub_le v u Y denom) (by norm_num : (0:ℝ)≤12001)) _
  unfold centeredFee
  push_cast
  linarith only [principal,rising,falling]

/-- A secant in the reciprocal coordinate yields a four-moment majorant. -/
noncomputable def reciprocalMomentEnvelope (A B d m₁ m₂ m₃ m₄ : ℝ) : ℝ :=
  m₁-d*m₂ + (d^2/((A+d)*(B+d)))*((A*B+d*(A+B))*m₃-d*A*B*m₄)

private theorem reciprocalEnvelope_term {A B x d : ℝ}
    (ap : 0<A) (ax : A≤x) (xb : x≤B) (dp : 0≤d) :
    1/(x+d) ≤ reciprocalMomentEnvelope A B d (1/x) (1/x^2) (1/x^3) (1/x^4) := by
  have xp : 0<x := ap.trans_le ax
  have bp : 0<B := xp.trans_le xb
  have xd : 0<x+d := by positivity
  have ad : 0<A+d := by positivity
  have bd : 0<B+d := by positivity
  have identity : reciprocalMomentEnvelope A B d (1/x) (1/x^2) (1/x^3) (1/x^4)-1/(x+d) =
      d^4*(x-A)*(B-x)/(x^4*(x+d)*(A+d)*(B+d)) := by
    unfold reciprocalMomentEnvelope
    field_simp [xp.ne',xd.ne',ad.ne',bd.ne']
    ring
  apply sub_nonneg.mp
  rw [identity]
  exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg dp _) (sub_nonneg.mpr ax)) (sub_nonneg.mpr xb))
    (by positivity)

theorem reciprocal_sum_le_moments {base count d : ℕ} (raw : ℕ → ℕ) (positive : 0<base)
    {m₁ m₂ m₃ m₄ : ℝ}
    (first : reciprocalMoment base count 1 raw ≤ m₁) (second : m₂ ≤ reciprocalMoment base count 2 raw)
    (third : reciprocalMoment base count 3 raw ≤ m₃) (fourth : m₄ ≤ reciprocalMoment base count 4 raw) :
    (∑ j ∈ range count,(raw j:ℝ)/((base+d+j:ℕ):ℝ)) ≤
      reciprocalMomentEnvelope base (↑(base+count-1):ℝ) d m₁ m₂ m₃ m₄ := by
  let A : ℝ := base
  let B : ℝ := (base+count-1:ℕ)
  let D : ℝ := d
  have ap : 0<A := by dsimp [A]; exact_mod_cast positive
  have upper : ∀ j ∈ range count, ((base+j:ℕ):ℝ)≤B := by
    intro j member
    have fit := mem_range.mp member
    dsimp [B]
    exact_mod_cast (by omega : base+j≤base+count-1)
  let t (e j : ℕ) := (raw j:ℝ)/((base+j:ℕ):ℝ)^e
  have term (j : ℕ) (member : j∈range count) :
      (raw j:ℝ)/((base+d+j:ℕ):ℝ) ≤ reciprocalMomentEnvelope A B D (t 1 j) (t 2 j) (t 3 j) (t 4 j) := by
    have low : A≤((base+j:ℕ):ℝ) := by dsimp [A]; exact_mod_cast (Nat.le_add_right base j)
    have factor := mul_le_mul_of_nonneg_left
      (reciprocalEnvelope_term (d:=D) ap low (upper j member) (by positivity : 0≤D)) (Nat.cast_nonneg (raw j))
    simp only [t,reciprocalMomentEnvelope,Nat.cast_add,pow_one] at factor ⊢
    dsimp [D] at factor ⊢
    rw [add_right_comm (base:ℝ) (d:ℝ) (j:ℝ)]
    convert factor using 1 <;> ring
  have actual :
      (∑ j ∈ range count,reciprocalMomentEnvelope A B D (t 1 j) (t 2 j) (t 3 j) (t 4 j)) =
        reciprocalMomentEnvelope A B D (reciprocalMoment base count 1 raw) (reciprocalMoment base count 2 raw)
          (reciprocalMoment base count 3 raw) (reciprocalMoment base count 4 raw) := by
    simp only [reciprocalMomentEnvelope,reciprocalMoment,t,sum_add_distrib,sum_sub_distrib,←mul_sum]
  have basePart := sub_le_sub first (mul_le_mul_of_nonneg_left second (by positivity : 0≤D))
  have inner := sub_le_sub
    (mul_le_mul_of_nonneg_left third (by positivity : 0≤A*B+D*(A+B)))
    (mul_le_mul_of_nonneg_left fourth (by positivity : 0≤D*A*B))
  refine (sum_le_sum term).trans ?_
  rw [actual]
  exact add_le_add basePart (mul_le_mul_of_nonneg_left inner (by positivity))

private theorem raw_variation_identity (raw : ℕ → ℕ) (count : ℕ) :
    (∑ j ∈ range count,(raw j-raw (j+1)))+raw count=raw 0+rawVariation raw count := by
  induction count with
  | zero => simp [rawVariation]
  | succ count ih =>
    simp only [rawVariation,sum_range_succ] at *
    omega

private theorem centered_tail_le_of_multiplier {base count d Y ticks : ℕ}
    (raw : ℕ → ℕ) (factor : ℕ → ℝ)
    (positive : 0<base) (denom : 0<Y) (last : raw count=0)
    (tickBound : ∀ j∈range count,centeredUpperTicks (base+d+j+1)≤ticks)
    (factorBound : ∀ j∈range count, factor j ≤ 1/((base+d+j:ℕ):ℝ))
    (increment : ∀ j∈range count,
      (incNumerator (base+d+j):ℝ)/incDenominator (base+d+j) ≤ factor j)
    {principalCap : ℝ} (principal : (∑ j ∈ range count,(raw j:ℝ)*factor j) ≤ principalCap) :
    ((∑ j ∈ range count,centeredFee (base+d+j) (up (raw j) Y) (up (raw (j+1)) Y):ℕ):ℝ) ≤
      (principalCap +
        ((raw 0+rawVariation raw count:ℕ):ℝ)*(ticks/(centeredPrecision:ℝ))+
        (rawVariation raw count:ℝ)/12001)/Y +
      (count:ℝ)/base+(count:ℝ)*(ticks/(centeredPrecision:ℝ))+(count:ℝ)/12001+3*count := by
  let C : ℝ := ticks/(centeredPrecision:ℝ)
  let weight (j : ℕ) : ℝ := ((base+d+j:ℕ):ℝ)
  have coeff : (∑ j ∈ range count,1/weight j) ≤ (count:ℝ)/base := by
    calc
      _ ≤ ∑ _ ∈ range count,(1:ℝ)/base := by
        apply sum_le_sum
        intro j _
        apply one_div_le_one_div_of_le (by exact_mod_cast positive)
        dsimp [weight]
        exact_mod_cast (by omega : base≤base+d+j)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  have rises := raw_variation_identity raw count
  rw [last,add_zero] at rises
  have realRises := congrArg (fun x : ℕ => (x:ℝ)) rises
  rw [Nat.cast_sum] at realRises
  have realFalls : (∑ j ∈ range count,(↑(raw (j+1)-raw j):ℝ))=(rawVariation raw count:ℝ) := by
    rw [rawVariation,Nat.cast_sum]
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ range count,
        (((raw j:ℝ)*factor j+(↑(raw j-raw (j+1)):ℝ)*C+
          (↑(raw (j+1)-raw j):ℝ)/12001)/Y +
          1/weight j+C+1/12001+3) := by
      apply sum_le_sum
      intro j member
      have h := centeredFee_le_raw_of_multiplier (u:=raw j) (v:=raw (j+1)) denom (by omega)
        (increment j member) (tickBound j member)
      calc
        _ ≤ _ := h
        _ = (((raw j:ℝ)*factor j+(↑(raw j-raw (j+1)):ℝ)*C+
          (↑(raw (j+1)-raw j):ℝ)/12001)/Y + factor j+C+1/12001+3) := by dsimp [C]; ring
        _ ≤ _ := by linarith only [factorBound j member]
    _ = ((∑ j ∈ range count,(raw j:ℝ)*factor j) +
          (↑(raw 0+rawVariation raw count:ℕ):ℝ)*C+(rawVariation raw count:ℝ)/12001)/Y +
        (∑ j ∈ range count,1/weight j)+(count:ℝ)*C+(count:ℝ)/12001+3*count := by
      simp only [div_eq_mul_inv,sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul,
        realRises,realFalls]
      ring
    _ ≤ _ := by
      have comp := div_le_div_of_nonneg_right (add_le_add_left (add_le_add_left principal
        (↑(raw 0+rawVariation raw count:ℕ)*C)) ((rawVariation raw count:ℝ)/12001))
        (by positivity : (0:ℝ)≤Y)
      exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add comp coeff) _) _) _

theorem centered_tail_le_of_principal {base count d Y ticks : ℕ} (raw : ℕ → ℕ)
    (positive : 0<base) (denom : 0<Y) (last : raw count=0)
    (tickBound : ∀ j∈range count,centeredUpperTicks (base+d+j+1)≤ticks)
    {principalCap : ℝ} (principal : (∑ j ∈ range count,(raw j:ℝ)/((base+d+j:ℕ):ℝ)) ≤ principalCap) :
    ((∑ j ∈ range count,centeredFee (base+d+j) (up (raw j) Y) (up (raw (j+1)) Y):ℕ):ℝ) ≤
      (principalCap +
        ((raw 0+rawVariation raw count:ℕ):ℝ)*(ticks/(centeredPrecision:ℝ))+
        (rawVariation raw count:ℝ)/12001)/Y +
      (count:ℝ)/base+(count:ℝ)*(ticks/(centeredPrecision:ℝ))+(count:ℝ)/12001+3*count := by
  apply centered_tail_le_of_multiplier raw (fun j => 1/((base+d+j:ℕ):ℝ)) positive denom last tickBound
    (fun _ _ => le_rfl) (fun j _ => increment_le_inv (by omega))
  simpa only [div_eq_mul_inv,one_mul] using principal

/-- One directed second moment bounds the shifted second moment at every later row. -/
theorem shifted_second_moment_lower {base count d : ℕ} {second : ℝ} (raw : ℕ → ℕ)
    (positive : 0<base) (moment : second ≤ ∑ j∈range count,(raw j:ℝ)/((base+j:ℕ):ℝ)^2) :
    ((base:ℝ)/(base+d))^2*second ≤ ∑ j∈range count,(raw j:ℝ)/((base+d+j:ℕ):ℝ)^2 := by
  have bp : (0:ℝ)<base := by exact_mod_cast positive
  calc
    _ ≤ ((base:ℝ)/(base+d))^2 * ∑ j∈range count,(raw j:ℝ)/((base+j:ℕ):ℝ)^2 :=
      mul_le_mul_of_nonneg_left moment (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      push_cast
      have ratio : (base:ℝ)/(base+d)/(base+j) ≤ 1/(base+d+j) := by
        rw [div_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_nonneg (show (0:ℝ)≤d by positivity) (show (0:ℝ)≤j by positivity)]
      have squared := pow_le_pow_left₀ (by positivity : 0≤(base:ℝ)/(base+d)/(base+j)) ratio 2
      calc
        _ = (raw j:ℝ)*((base:ℝ)/(base+d)/(base+j))^2 := by
          field_simp [show (base:ℝ)+d≠0 by positivity,show (base:ℝ)+j≠0 by positivity] <;> ring
        _ ≤ (raw j:ℝ)*(1/(base+d+j:ℝ))^2 := mul_le_mul_of_nonneg_left squared (by positivity)
        _ = (raw j:ℝ)/(base+d+j:ℝ)^2 := by rw [div_pow,one_pow,mul_one_div]

/-- Reuse the second moment to retain the quadratic term of the logarithmic increment. -/
theorem centered_tail_le_of_corrected_principal {base count d Y ticks : ℕ} (raw : ℕ → ℕ)
    (positive : 0<base) (start : 3334≤base+d) (denom : 0<Y) (last : raw count=0)
    (tickBound : ∀ j∈range count,centeredUpperTicks (base+d+j+1)≤ticks)
    {principalCap second : ℝ}
    (principal : (∑ j∈range count,(raw j:ℝ)/((base+d+j:ℕ):ℝ)) ≤ principalCap)
    (moment : second ≤ ∑ j∈range count,(raw j:ℝ)/((base+j:ℕ):ℝ)^2) :
    ((∑ j∈range count,centeredFee (base+d+j) (up (raw j) Y) (up (raw (j+1)) Y):ℕ):ℝ) ≤
      (principalCap-(4999/10000:ℝ)*((base:ℝ)/(base+d))^2*second +
        ((raw 0+rawVariation raw count:ℕ):ℝ)*(ticks/(centeredPrecision:ℝ))+
        (rawVariation raw count:ℝ)/12001)/Y +
      (count:ℝ)/base+(count:ℝ)*(ticks/(centeredPrecision:ℝ))+(count:ℝ)/12001+3*count := by
  let factor := fun j : ℕ => 1/((base+d+j:ℕ):ℝ)-(4999/10000:ℝ)/((base+d+j:ℕ):ℝ)^2
  apply centered_tail_le_of_multiplier raw factor positive denom last tickBound
    (fun j _ => sub_le_self _ (by positivity)) (fun _ _ => increment_le_inv_sub_square (by omega))
  have secondLower := shifted_second_moment_lower (d:=d) raw positive moment
  have weighted := mul_le_mul_of_nonneg_left secondLower (by norm_num : (0:ℝ)≤4999/10000)
  have separates : (∑ j∈range count,(raw j:ℝ)*factor j) =
      (∑ j∈range count,(raw j:ℝ)/((base+d+j:ℕ):ℝ)) -
        (4999/10000:ℝ)*(∑ j∈range count,(raw j:ℝ)/((base+d+j:ℕ):ℝ)^2) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [factor]
    ring
  rw [separates]
  linarith only [principal,weighted]

theorem shared_centered_tail_le {base count d Y ticks : ℕ} (raw : ℕ → ℕ)
    (positive : 0<base) (denom : 0<Y) (last : raw count=0)
    (tickBound : ∀ j∈range count,centeredUpperTicks (base+d+j+1)≤ticks)
    {m₁ m₂ m₃ m₄ : ℝ}
    (first : reciprocalMoment base count 1 raw ≤ m₁) (second : m₂ ≤ reciprocalMoment base count 2 raw)
    (third : reciprocalMoment base count 3 raw ≤ m₃) (fourth : m₄ ≤ reciprocalMoment base count 4 raw) :
    ((∑ j ∈ range count,centeredFee (base+d+j) (up (raw j) Y) (up (raw (j+1)) Y):ℕ):ℝ) ≤
      (reciprocalMomentEnvelope base (↑(base+count-1):ℝ) d m₁ m₂ m₃ m₄ +
        ((raw 0+rawVariation raw count:ℕ):ℝ)*(ticks/(centeredPrecision:ℝ))+
        (rawVariation raw count:ℝ)/12001)/Y +
      (count:ℝ)/base+(count:ℝ)*(ticks/(centeredPrecision:ℝ))+(count:ℝ)/12001+3*count :=
  centered_tail_le_of_principal raw positive denom last tickBound
    (reciprocal_sum_le_moments (d:=d) raw positive first second third fourth)

/-- The reciprocal principal can be split while retaining the single
variation and rounding estimate for the complete tail. -/
theorem reciprocal_sum_le_two_panels {base left right d : ℕ} (raw : ℕ → ℕ)
    {leftCap rightCap : ℝ}
    (leftBound : (∑ j ∈ range left,(raw j:ℝ)/((base+d+j:ℕ):ℝ)) ≤ leftCap)
    (rightBound : (∑ j ∈ range right,(raw (left+j):ℝ)/((base+left+d+j:ℕ):ℝ)) ≤ rightCap) :
    (∑ j ∈ range (left+right),(raw j:ℝ)/((base+d+j:ℕ):ℝ)) ≤ leftCap+rightCap := by
  rw [sum_range_add]
  exact add_le_add leftBound (by
    simpa only [Nat.add_assoc,Nat.add_left_comm d left] using rightBound)

private theorem tail_ticks_from_block {k upper power correction : ℕ}
    (low : 3584 ≤ k) (high : k ≤ upper) (block : power ≤ k/256)
    (room : 4*69315*upper*centeredPrecision ≤ 100*100000*128*2^power*correction) :
    centeredUpperTicks k ≤ 21100000+correction := by
  have rounded : up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)) ≤ correction := by
    apply (ceilDiv_le_iff_le_mul (by positivity)).mpr
    have powers : (2:ℕ)^power ≤ 2^(k/256) := Nat.pow_le_pow_right (by decide) block
    calc
      _ ≤ 4*69315*upper*centeredPrecision :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
      _ ≤ 100*100000*128*2^power*correction := room
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ powers)
  rw [centeredUpperTicks,ite_eq_right (by omega : ¬k<3584)]
  exact (min_le_right _ _).trans (by omega)

private theorem bridge_tail_ticks {k : ℕ} (low : 9237≤k) (high : k≤30340) :
    centeredUpperTicks k≤21100100 :=
  tail_ticks_from_block (upper:=30340) (power:=36) (correction:=100)
    (by omega) high (by omega) (by decide)

theorem compressed_tail_ticks_through30896 {k : ℕ} (low : 8194 ≤ k) (high : k ≤ 30896) :
    centeredUpperTicks k ≤ 21100500 := by
  by_cases first : k < 8448
  · exact tail_ticks_from_block (upper:=8447) (power:=32) (correction:=500)
      (by omega) (by omega) (by omega) (by decide)
  by_cases second : k < 8704
  · exact tail_ticks_from_block (upper:=8703) (power:=33) (correction:=500)
      (by omega) (by omega) (by omega) (by decide)
  · exact tail_ticks_from_block (upper:=30896) (power:=34) (correction:=500)
      (by omega) high (by omega) (by decide)

theorem compressed_tail_ticks_through30824 {k : ℕ} (low : 8194 ≤ k) (high : k ≤ 30824) :
    centeredUpperTicks k ≤ 21100500 :=
  compressed_tail_ticks_through30896 low (by omega)

theorem compressed_tail_ticks {k : ℕ} (low : 8194 ≤ k) (high : k ≤ 30696) :
    centeredUpperTicks k ≤ 21100500 :=
  compressed_tail_ticks_through30824 low (by omega)

noncomputable def bridgeTailEnvelope (raw : ℕ → ℕ) (d : ℕ) (m₁ m₂ m₃ m₄ : ℝ) : ℝ :=
  (reciprocalMomentEnvelope 9236 29035 d m₁ m₂ m₃ m₄ +
    ((raw 0+rawVariation raw 19800:ℕ):ℝ)*(21100100/(centeredPrecision:ℝ))+
    (rawVariation raw 19800:ℝ)/12001)/(↑(29036+d):ℝ)+59405

theorem bridge_centered_tail_le {d : ℕ} (raw : ℕ → ℕ)
    (shift : d≤1304) (last : raw 19800=0) {m₁ m₂ m₃ m₄ : ℝ}
    (first : reciprocalMoment 9236 19800 1 raw ≤ m₁) (second : m₂ ≤ reciprocalMoment 9236 19800 2 raw)
    (third : reciprocalMoment 9236 19800 3 raw ≤ m₃) (fourth : m₄ ≤ reciprocalMoment 9236 19800 4 raw) :
    ((∑ j ∈ range 19800,centeredFee (9236+d+j) (up (raw j) (29036+d))
      (up (raw (j+1)) (29036+d)) : ℕ):ℝ) ≤ bridgeTailEnvelope raw d m₁ m₂ m₃ m₄ := by
  have bound := shared_centered_tail_le (base:=9236) (count:=19800) (d:=d) (ticks:=21100100)
    (Y:=29036+d) raw (by decide) (by omega) last (fun j live => by
      have fit := mem_range.mp live
      exact bridge_tail_ticks (by omega) (by omega)) first second third fourth
  have rounding : (19800:ℝ)/9236+19800*(21100100/(centeredPrecision:ℝ))+19800/12001+3*19800
      ≤ 59405 := by norm_num [centeredPrecision]
  refine bound.trans ?_
  unfold bridgeTailEnvelope
  norm_num only [Nat.cast_ofNat] at *
  linarith only [rounding]

/-- Keep the boundary Abel term in the exact prefix and replace the remaining
19,800 terms by the same directed moments used by every row. -/
theorem bridge_centered_suffix_le {d : ℕ} (fees raw : ℕ → ℕ)
    (shift : d≤1304) (last : raw 19800=0)
    (reads : ∀ j<19800, fees (9236+d+j)=up (raw j) (29036+d)) {m₁ m₂ m₃ m₄ : ℝ}
    (first : reciprocalMoment 9236 19800 1 raw ≤ m₁) (second : m₂ ≤ reciprocalMoment 9236 19800 2 raw)
    (third : reciprocalMoment 9236 19800 3 raw ≤ m₃) (fourth : m₄ ≤ reciprocalMoment 9236 19800 4 raw) :
    (centeredSuffix (29036+d-3200) fees:ℝ) ≤
      ((∑ j ∈ range (6036+d),centeredFee (3200+j) (fees (3200+j)) (fees (3200+j+1)):ℕ):ℝ) +
      bridgeTailEnvelope raw d m₁ m₂ m₃ m₄ := by
  have split : centeredSuffix (29036+d-3200) fees =
      (∑ j ∈ range (6036+d),centeredFee (3200+j) (fees (3200+j)) (fees (3200+j+1))) +
      ∑ j ∈ range 19800,centeredFee (9236+d+j) (up (raw j) (29036+d))
        (up (raw (j+1)) (29036+d)) := by
    unfold centeredSuffix
    rw [show 29036+d-3200=6036+d+19800 by omega,sum_range_add]
    refine congrArg₂ Nat.add ?_ ?_
    · apply sum_congr rfl
      intro j member
      have live := mem_range.mp member
      simp only [ite_eq_left (show j<6036+d+19800 by omega),
        ite_eq_left (show j+1<6036+d+19800 by omega)]
      rw [Nat.add_assoc]
    · apply sum_congr rfl
      intro j member
      have live := mem_range.mp member
      have here : 3200+(6036+d+j)=9236+d+j := by omega
      have next : 3200+(6036+d+j+1)=9236+d+(j+1) := by omega
      simp only [ite_eq_left (show 6036+d+j<6036+d+19800 by omega),here,reads j live]
      by_cases fit : j+1<19800
      · rw [ite_eq_left (show 6036+d+j+1<6036+d+19800 by omega),next,reads _ fit]
      · rw [ite_eq_right (show ¬6036+d+j+1<6036+d+19800 by omega),show j+1=19800 by omega,last]
        have zero : up 0 (29036+d)=0 :=
          Nat.eq_zero_of_le_zero ((ceilDiv_le_iff_le_mul (by omega)).mpr (by simp))
        rw [zero]
  rw [split,Nat.cast_add]
  exact add_le_add_right (bridge_centered_tail_le raw shift last first second third fourth) _

#print axioms reciprocal_sum_le_moments
#print axioms shared_centered_tail_le
#print axioms shifted_second_moment_lower
#print axioms centered_tail_le_of_corrected_principal
#print axioms compressed_tail_ticks
#print axioms compressed_tail_ticks_through30824
#print axioms reciprocal_sum_le_two_panels
#print axioms bridge_centered_suffix_le

end OppermannP2.HalfTerminalQuadratic
