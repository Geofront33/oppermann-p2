import OppermannP2.Analytic.TailA8NoPsiPrice
import OppermannP2.Analytic.SparsePsiEarly
import OppermannP2.Analytic.CompactThetaVerified
import OppermannP2.HalfTableWide

/-! The D3 quarter-block prices from checked prime estimates alone. -/

namespace OppermannP2.HalfTable

open Real Finset LegendreP2 DusartReduction DyadicPrimeMass ExplicitPrimeEstimates
open TailA8Repriced (error_without_finite_psi)
open TailA8Repriced.NoFinitePsi (fractionalSqrt)
open private ExplicitPrimeEstimates.quarter_sqrt_growth from OppermannP2.Analytic.ExplicitPrimeEstimates
open private TailA8Repriced.fractionalSqrt_checked from OppermannP2.Analytic.TailA8NoPsiPrice

def quarterErrorNumerator (u : ℕ) : ℕ := if 100≤u ∧ u<248 then 63*u*1000 else 78

def quarterErrorDenominator (u : ℕ) : ℕ :=
  if 100≤u ∧ u<248 then 4000*fractionalSqrt (u%8)*2^(u/8) else u^3

private theorem quarterErrorDenominator_pos {u : ℕ} (hu : 88≤u) : 0<quarterErrorDenominator u := by
  unfold quarterErrorDenominator
  split
  · have h := (TailA8Repriced.fractionalSqrt_checked ⟨u%8,Nat.mod_lt _ (by decide)⟩).1
    positivity
  · positivity

private theorem boundary_le_succ (u : ℕ) : boundary u ≤ boundary (u+1) := by
  unfold boundary
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

private theorem boundary_log_lower (u : ℕ) : 0.1725*(u:ℝ)≤log (boundary u) := by
  rw [boundary_log]
  have h : (0.69:ℝ)≤log 2 := by linarith only [log_two_gt_d9]
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) u)]

theorem quarterError_sound {u : ℕ} (hu : 88≤u) :
    D (boundary (u+1))-D (boundary u) ≤ (quarterErrorNumerator u:ℝ)/quarterErrorDenominator u := by
  have h88 : (88:ℝ)≤u := by exact_mod_cast hu
  have up : 0<(u:ℝ) := by linarith only [h88]
  have hp (a : ℕ) : 0<boundary a := rpow_pos_of_pos (by norm_num) _
  have logLo := boundary_log_lower u
  have hab := boundary_le_succ u
  have age : (2:ℝ)^22≤boundary u := by
    unfold boundary
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith only [h88])
  by_cases mid : 100≤u ∧ u<248
  · have value := (abs_le.mp (error_without_finite_psi TailPrimeInputsRH.rh mid.1)).2
    simpa only [quarterErrorNumerator,quarterErrorDenominator,ite_eq_left mid,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat] using value
  simp only [quarterErrorNumerator,quarterErrorDenominator,ite_eq_right mid,Nat.cast_pow,Nat.cast_ofNat]
  by_cases high : 248≤u
  · have h : (248:ℝ)≤u := by exact_mod_cast high
    have logSize : (26:ℝ)≤0.1725*u := by linarith only [h]
    have len : log (boundary (u+1)/boundary u)≤0.7 := by
      rw [log_div (hp _).ne' (hp _).ne',boundary_log,boundary_log]
      push_cast
      have eq : ((u:ℝ)+1)/4*log 2-(u:ℝ)/4*log 2 = log 2/4 := by ring
      rw [eq]
      linarith only [log_two_lt_d9]
    have raw := (abs_le.mp (reciprocal_error CompactThetaCount.theta4
      ((by norm_num : (2:ℝ)≤(2:ℝ)^22).trans age) hab logSize logLo len)).2
    apply raw.trans
    have square : (248:ℝ)^2≤(u:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h 2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 78*0.1725^5*248^2*(u:ℝ)^3 := by
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 78*0.1725^5*(u:ℝ)^2*(u:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left square (by norm_num)) (by positivity)
      _ = _ := by ring
  have small : u+1≤100 := by omega
  have bSize : boundary (u+1)≤SparsePsiEarly.bound := by
    have h : ((u+1:ℕ):ℝ)≤100 := by exact_mod_cast small
    unfold boundary
    rw [show (SparsePsiEarly.bound:ℝ)=(2:ℝ)^(25:ℕ) by norm_num [SparsePsiEarly.bound],←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [h]
  have one : (1:ℝ)<boundary u := (by norm_num : (1:ℝ)<(2:ℝ)^22).trans_le age
  have raw := root_difference_upper_of_local one hab (by positivity : 0<0.1725*(u:ℝ)) logLo
    (by positivity : 0<2048*((u:ℝ)/88)^2) (ExplicitPrimeEstimates.quarter_sqrt_growth hu) (fun t loc => by
      have bounds := SparsePsiEarly.theta_both (by linarith only [age,loc.1, (by norm_num : (1427:ℝ)≤2^22)])
        (loc.2.trans bSize)
      unfold E
      exact ⟨by linarith only [bounds.1],by linarith only [bounds.2,sqrt_nonneg t]⟩)
  apply raw.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right (show (2:ℝ)≤78*0.1725*2048/88^2 by norm_num)
    (pow_nonneg up.le 3) using 1
  ring

def quarterCharge (u : ℕ) : ℕ :=
  let k := 3*u^3
  let v := quarterErrorDenominator u
  let e := quarterErrorNumerator u
  Elementary.up scale u + Elementary.up (scale*(v+k*e)) (k*v) - scale/(2*u^2)

theorem quarterCharge_sound {u : ℕ} (hu : 88≤u) :
    (scale:ℝ)*∑ p∈block u (u+1),1/(p:ℝ) ≤ quarterCharge u := by
  let U : ℝ := u
  have up : 0<U := by dsimp [U]; exact_mod_cast (show 0<u by omega)
  have lp : 0<log (boundary u) := (mul_pos (by norm_num : 0<(0.1725:ℝ)) up).trans_le (boundary_log_lower u)
  have hp : 0<log (boundary (u+1)) := lp.trans_le
    (log_le_log (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (boundary_le_succ u))
  have ratio : log (log (boundary (u+1)))-log (log (boundary u))=log (1+1/U) := by
    rw [←log_div hp.ne' lp.ne',boundary_log,boundary_log]
    congr 1
    dsimp [U] at up ⊢
    push_cast
    field_simp [up.ne', (log_pos (by norm_num : (1:ℝ)<2)).ne']
  have d := quarterError_sound hu
  have lg := (log_bounds (by positivity : 0≤1/U)).2
  rw [show (∑ p ∈ block u (u+1),1/(p:ℝ)) = Cutpoints.cumulative ⌊boundary (u+1)⌋₊-
    Cutpoints.cumulative ⌊boundary u⌋₊ from PrimeMass.bin_eq (Nat.floor_mono (boundary_le_succ u))]
  unfold D at d
  let k := 3*u^3
  let v := quarterErrorDenominator u
  let e := quarterErrorNumerator u
  have den : 0<v := quarterErrorDenominator_pos hu
  have kp : 0<k := by dsimp [k]; positivity
  have below : (Cutpoints.cumulative ⌊boundary (u+1)⌋₊-Cutpoints.cumulative ⌊boundary u⌋₊) ≤
      1/U-1/(2*U^2)+((v+k*e:ℕ):ℝ)/(k*v:ℕ) := by
    rw [←ratio] at lg
    have combine : (1/U)^3/3+(e:ℝ)/v = ((v+k*e:ℕ):ℝ)/(k*v:ℕ) := by
      dsimp [U,k]
      push_cast
      have vp : (0:ℝ)<v := Nat.cast_pos.mpr den
      field_simp <;> ring
    linarith only [d,lg,combine,show (1/U)^2/2=1/(2*U^2) by field_simp]
  let total := Elementary.up scale u + Elementary.up (scale*(v+k*e)) (k*v)
  let debit := scale/(2*u^2)
  have upl (a b : ℕ) (hp : 0<b) : (a:ℝ)/b ≤ Elementary.up a b := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
    exact_mod_cast (show a≤Elementary.up a b*b from by
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul hp).mp (le_refl (a ⌈/⌉ b)))
  have lo : (debit:ℝ)≤(scale:ℝ)/(2*U^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [debit,U]
    exact_mod_cast Nat.div_mul_le_self scale (2*u^2)
  have first := upl scale u (by omega)
  have next := upl (scale*(v+k*e)) (k*v) (Nat.mul_pos kp den)
  have bound : (scale:ℝ)*(Cutpoints.cumulative ⌊boundary (u+1)⌋₊-Cutpoints.cumulative ⌊boundary u⌋₊) ≤
      (total:ℝ)-debit := by
    have raw := mul_le_mul_of_nonneg_left below (Nat.cast_nonneg scale)
    simp only [U] at lo raw
    have scaled : (scale:ℝ)*(1/(u:ℝ)-1/(2*(u:ℝ)^2)+((v+k*e:ℕ):ℝ)/(k*v:ℕ)) =
        (scale:ℝ)/u-(scale:ℝ)/(2*(u:ℝ)^2)+((scale*(v+k*e):ℕ):ℝ)/(k*v:ℕ) := by
      push_cast
      ring
    rw [scaled] at raw
    simp only [total,Nat.cast_add]
    linarith only [first,next,lo,raw]
  change _≤((total-debit:ℕ):ℝ)
  by_cases h : debit≤total
  · rwa [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact bound.trans (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h)))

#print axioms quarterError_sound
#print axioms quarterCharge_sound

end OppermannP2.HalfTable
