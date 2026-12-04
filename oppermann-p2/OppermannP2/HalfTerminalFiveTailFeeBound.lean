import OppermannP2.HalfTerminalQuadraticCenteredCost
import OppermannP2.HalfTerminalFiveTailMoments

/-! Bound an integer centered fee by the common ceiling and its change. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open HalfTerminalQuadratic (centeredFee centeredUpperTicks centeredPrecision incNumerator incDenominator)
open Finset

set_option maxRecDepth 16000

private theorem up_le_real_add_one (a b : ℕ) (pos : 0 < b) : (up a b:ℝ) ≤ (a:ℝ)/b+1 := by
  have realPos : (0:ℝ)<b := by exact_mod_cast pos
  have mulBound : up a b*b≤a+b :=
    (Nat.div_mul_le_self (a+b-1) b).trans (Nat.sub_le _ _)
  calc
    (up a b:ℝ) ≤ ((a+b:ℕ):ℝ)/b := (le_div_iff₀ realPos).mpr (by exact_mod_cast mulBound)
    _ = (a:ℝ)/b+1 := by rw [Nat.cast_add,add_div,div_self realPos.ne']

private theorem up_sub_le (a b h : ℕ) (pos : 0 < h) :
    ((up a h-up b h:ℕ):ℝ) ≤ ((a-b:ℕ):ℝ)/h+1 := by
  have y : (0:ℝ)<h := by exact_mod_cast pos
  by_cases order : up b h≤up a h
  · rw [Nat.cast_sub order]
    have diff : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
      by_cases ba : b≤a
      · rw [Nat.cast_sub ba]
      · have ab : a≤b := by omega
        rw [Nat.sub_eq_zero_of_le ab,Nat.cast_zero,sub_nonpos]
        exact_mod_cast ab
    calc
      _ ≤ (a:ℝ)/h+1-(b:ℝ)/h := sub_le_sub (up_le_real_add_one a h pos) (up_real b h pos)
      _ = ((a:ℝ)-b)/h+1 := by rw [sub_div]; ring
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right diff y.le) le_rfl
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge order),Nat.cast_zero]
    positivity

private theorem rounded_change (a b h t p : ℕ) (height : 0 < h) (precision : 0 < p) (tick : t≤p) :
    (up ((up a h-up b h)*t) p:ℝ) ≤ ((a-b:ℕ):ℝ)/h*((t:ℝ)/p)+2 := by
  have unit : (t:ℝ)/p≤1 := (div_le_one (by exact_mod_cast precision)).mpr (by exact_mod_cast tick)
  have scaled := mul_le_mul_of_nonneg_right (up_sub_le a b h height) (show 0≤(t:ℝ)/p by positivity)
  have rounded := up_le_real_add_one ((up a h-up b h)*t) p precision
  rw [Nat.cast_mul,mul_div_assoc] at rounded
  rw [add_mul,one_mul] at scaled
  linarith only [rounded,scaled,unit]

private theorem increment_le_inverse {k : ℕ} (pos : 0 < k) :
    (incNumerator k:ℝ)/incDenominator k≤1/(k:ℝ) := by
  have cap : incNumerator k≤6*k*k := by
    unfold incNumerator
    have order : 3*k≤6*k*k := calc
      3*k ≤ 6*k := by omega
      _ = 6*k*1 := (Nat.mul_one _).symm
      _ ≤ 6*k*k := Nat.mul_le_mul_left _ pos
    omega
  have realPos : (0:ℝ)<k := by exact_mod_cast pos
  have denom : (0:ℝ) < incDenominator k := by
    unfold incDenominator
    positivity
  calc
    _ ≤ ((6*k*k:ℕ):ℝ)/incDenominator k :=
      div_le_div_of_nonneg_right (by exact_mod_cast cap) denom.le
    _ = _ := by
      unfold incDenominator
      push_cast
      field_simp

private theorem rounded_increment (a h k : ℕ) (height : 0 < h) (score : 0 < k) :
    (up (up a h*incNumerator k) (incDenominator k):ℝ) ≤ (a:ℝ)/h/k+2 := by
  have pos : 0 < incDenominator k := by unfold incDenominator; positivity
  have kpos : (0:ℝ)<k := by exact_mod_cast score
  have upper := up_le_real_add_one (up a h*incNumerator k) (incDenominator k) pos
  rw [Nat.cast_mul,mul_div_assoc] at upper
  have one : 1≤k := score
  have unit : (1:ℝ)/k≤1 := (div_le_one kpos).mpr (by exact_mod_cast one)
  have factor : (up a h:ℝ)*((incNumerator k:ℝ)/incDenominator k)≤(up a h:ℝ)/k :=
    (mul_le_mul_of_nonneg_left (increment_le_inverse score) (Nat.cast_nonneg (α:=ℝ) (up a h))).trans_eq
      (by ring)
  have known := div_le_div_of_nonneg_right (up_le_real_add_one a h height) kpos.le
  rw [add_div] at known
  linarith only [upper,factor,known,unit]

theorem sharedTicks_le {k : ℕ} (early : 7921≤k) (late : k≤29088) : centeredUpperTicks k≤21107000 := by
  unfold centeredUpperTicks
  rw [ite_eq_right (by omega : ¬k<3584)]
  apply (min_le_right _ _).trans
  have exp : 30≤k/256 := by omega
  have denom : 1280000000*2^30≤100*100000*128*2^(k/256) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exp)
  have num : 4*69315*k*centeredPrecision≤4*69315*29088*centeredPrecision := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ late)
  have cost : up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256))≤7000 := by
    have pos : 0<100*100000*128*2^(k/256) := by positivity
    apply (ceilDiv_le_iff_le_mul pos).mpr
    exact num.trans ((by decide : 4*69315*29088*centeredPrecision≤(1280000000*2^30)*7000).trans
      (Nat.mul_le_mul_right _ denom))
  omega

theorem centeredFee_ceiling_bound {k h a b upper : ℕ} (score : 0<k) (height : 0<h)
    (ticks : centeredUpperTicks (k+1)≤upper) (fit : upper≤centeredPrecision) :
    (centeredFee k (up a h) (up b h):ℝ) ≤ (a:ℝ)/h/k +
      ((a-b:ℕ):ℝ)/h*((upper:ℝ)/10^12)+((b-a:ℕ):ℝ)/h/12001+6 := by
  have first := rounded_increment a h k height score
  have fall := rounded_change a b h _ centeredPrecision height (by decide) (ticks.trans fit)
  have rise := rounded_change b a h 1 12001 height (by decide) (by decide)
  rw [Nat.mul_one,Nat.cast_one,←mul_div_assoc,mul_one] at rise
  have pos : 0≤((a-b:ℕ):ℝ)/h := by positivity
  have larger := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast ticks : (centeredUpperTicks (k+1):ℝ)≤upper)
      (show (0:ℝ)≤centeredPrecision by positivity)) pos
  unfold centeredFee
  rw [Nat.cast_add,Nat.cast_add]
  simp only [centeredPrecision,Nat.cast_pow,Nat.cast_ofNat] at fall larger ⊢
  simp only [Nat.cast_ofNat] at rise
  linarith only [first,fall,rise,larger]

theorem shared_centeredFee_bound {k h a b : ℕ} (score : 7921≤k) (within : k<29088) (height : 0 < h) :
    (centeredFee k (up a h) (up b h):ℝ) ≤ (a:ℝ)/h/k +
      ((a-b:ℕ):ℝ)/h*((21107000:ℝ)/10^12)+((b-a:ℕ):ℝ)/h/12001+6 :=
  centeredFee_ceiling_bound (by omega) height (sharedTicks_le (by omega) (by omega)) (by decide)

noncomputable def sharedMomentBound (S : Finset ℕ) (x c : ℕ → ℝ) (d : ℝ) : ℝ :=
  tailMoment S x c 0 - d*tailMoment S x c 1 + d^2*tailMoment S x c 2 -
  d^3*tailMoment S x c 3 + d^4*tailMoment S x c 4 - d^5*tailMoment S x c 5 +
  d^6*tailMoment S x c 6 - d^7*tailMoment S x c 7 + d^8*tailMoment S x c 8

theorem centeredFee_envelope_sum_le (S : Finset ℕ)
    (score ceiling next ticks : ℕ → ℕ) (x : ℕ → ℝ) {h : ℕ} {d : ℝ}
    (height : 0<h) (shift : 0≤d)
    (domain : ∀ a∈S, 0<x a ∧ (score a:ℝ)=x a+d)
    (variation : ∀ a∈S, centeredUpperTicks (score a+1)≤ticks a ∧ ticks a≤centeredPrecision) :
    (∑ a∈S, (centeredFee (score a) (up (ceiling a) h) (up (next a) h):ℝ)) ≤
      sharedMomentBound S x (fun a => ceiling a) d/h +
      (∑ a∈S, ((ceiling a-next a:ℕ):ℝ)*ticks a)/h/10^12 +
      (∑ a∈S, ((next a-ceiling a:ℕ):ℝ))/h/12001+6*S.card := by
  have localBound (a : ℕ) (member : a∈S) :
      (centeredFee (score a) (up (ceiling a) h) (up (next a) h):ℝ) ≤ (ceiling a:ℝ)/h/(score a:ℝ) +
        ((ceiling a-next a:ℕ):ℝ)/h*((ticks a:ℝ)/10^12) +
        ((next a-ceiling a:ℕ):ℝ)/h/12001+6 := by
    have scorePos : (0:ℝ)<score a := by
      rw [(domain a member).2]
      exact add_pos_of_pos_of_nonneg (domain a member).1 shift
    exact centeredFee_ceiling_bound (by exact_mod_cast scorePos) height
      (variation a member).1 (variation a member).2
  have main := shifted_tail_le_moments S x (fun a => (ceiling a:ℝ))
    (fun a member => (domain a member).1) (fun _ _ => Nat.cast_nonneg _) shift
  have moment : (∑ a∈S, (ceiling a:ℝ)/(x a+d))/h ≤ sharedMomentBound S x (fun a => ceiling a) d/h :=
    div_le_div_of_nonneg_right main (Nat.cast_nonneg _)
  refine (sum_le_sum localBound).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ) 6]
  have swap (a : ℕ) (member : a∈S) :
      (ceiling a:ℝ)/h/(score a:ℝ) = (ceiling a:ℝ)/(x a+d)/h := by
    rw [(domain a member).2]
    ring
  have fall (a : ℕ) :
      ((ceiling a-next a:ℕ):ℝ)/h*((ticks a:ℝ)/10^12) =
        ((ceiling a-next a:ℕ):ℝ)*ticks a/h/10^12 := by ring
  rw [sum_congr rfl swap, sum_congr rfl (fun a _ => fall a)]
  simp only [←sum_div]
  linarith only [moment]

theorem shared_centeredFee_sum_le (S : Finset ℕ) (score ceiling next : ℕ → ℕ) (x : ℕ → ℝ)
    {h : ℕ} {d : ℝ} (height : 0 < h) (shift : 0≤d)
    (domain : ∀ a ∈ S, 7921 ≤ score a ∧ score a < 29088 ∧ 0 < x a ∧ (score a:ℝ)=x a+d) :
    (∑ a∈S, (centeredFee (score a) (up (ceiling a) h) (up (next a) h):ℝ)) ≤
      sharedMomentBound S x (fun a => ceiling a) d/h +
      (∑ a∈S, ((ceiling a-next a:ℕ):ℝ))/h*((21107000:ℝ)/10^12) +
      (∑ a∈S, ((next a-ceiling a:ℕ):ℝ))/h/12001+6*S.card := by
  have localBound (a : ℕ) (member : a∈S) :=
    shared_centeredFee_bound (a:=ceiling a) (b:=next a) (domain a member).1 (domain a member).2.1 height
  have main := shifted_tail_le_moments S x (fun a => (ceiling a:ℝ))
    (fun a member => (domain a member).2.2.1) (fun _ _ => Nat.cast_nonneg _) shift
  have moment : (∑ a∈S, (ceiling a:ℝ)/(x a+d))/h ≤ sharedMomentBound S x (fun a => ceiling a) d/h :=
    div_le_div_of_nonneg_right main (Nat.cast_nonneg _)
  refine (sum_le_sum localBound).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ) 6,
    ←sum_mul,←sum_div]
  have swap (a : ℕ) (member : a∈S) :
      (ceiling a:ℝ)/h/(score a:ℝ) = (ceiling a:ℝ)/(x a+d)/h := by
    rw [(domain a member).2.2.2]
    ring
  rw [sum_congr rfl swap,←sum_div]
  linarith only [moment]

#print axioms sharedTicks_le
#print axioms centeredFee_ceiling_bound
#print axioms centeredFee_envelope_sum_le
#print axioms shared_centeredFee_bound
#print axioms shared_centeredFee_sum_le

end OppermannP2.HalfTerminalFive
