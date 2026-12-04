import LegendreP2.GreavesWheelPeriod
import LegendreP2.Bilinear
import Mathlib.NumberTheory.ZetaValues
import OppermannP2.DyadicBand

namespace OppermannP2

open Finset LegendreP2 LegendreP2.Bilinear
open scoped BigOperators

noncomputable section

-- The Bernoulli proof below adapts DyadicTentFourier.lean in the
-- frozen Legendre project. The final theorem applies to arbitrary
-- nonnegative left endpoints and shortens the radius to n / 2.
private def B (x : ℝ) : ℝ := bernoulliFun 2 (Int.fract x)

private theorem small_tent {a x : ℝ} (au : a<1) (hx : 0≤x) (xu : x<1) :
    latticeTent a 1 x=max 0 (a-x)+max 0 (a-(1-x)) := by
  let f:=fun k : ℤ=>max 0 (a-|(k:ℝ)*1+x|)
  have cut : ∑' k:ℤ,f k=∑k∈({0,-1}:Finset ℤ),f k := by
    apply tsum_eq_sum
    intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    apply max_eq_left
    by_cases pos : 0<k
    · have le : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      linarith [le_abs_self ((k:ℝ)*1+x)]
    · have le : (k:ℝ)≤ -2 := by exact_mod_cast (show k≤ -2 by omega)
      linarith [neg_le_abs ((k:ℝ)*1+x)]
  change (∑'k:ℤ,f k)=_
  rw [cut]
  simp [f,abs_of_nonneg hx,abs_of_nonpos (by linarith : -1+x≤0)]
  ring_nf

private theorem small_B {a x : ℝ} (ha : 0≤a) (au : a<1) (hx : 0≤x) (xu : x<1) :
    2*(latticeTent a 1 x-a^2)=2*B x-B (x+a)-B (x-a) := by
  rw [small_tent au hx xu]
  have plus : Int.fract (x+a) = if x+a<1 then x+a else x+a-1 := by
    split_ifs with e
    · exact Int.fract_eq_self.mpr ⟨by linarith,e⟩
    · rw [←Int.fract_sub_one (x+a)]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  have minus : Int.fract (x-a) = if a≤x then x-a else x-a+1 := by
    split_ifs with e
    · exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    · rw [←Int.fract_add_one (x-a)]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  simp only [B,bernoulliFun_two,Int.fract_eq_self.mpr ⟨hx,xu⟩,plus,minus]
  by_cases p : x+a<1 <;> by_cases m : a≤x <;>
    simp only [p,m,ite_true,ite_false,max_def] <;> split_ifs <;> linarith

private theorem radius_period {a : ℝ} (ha : 0≤a) (x : ℝ) (j : ℕ) :
    latticeTent (a+j) 1 x-(a+j)^2=latticeTent a 1 x-a^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [←add_assoc,LegendreP2.Greaves.Wheel.lattice_period (add_nonneg ha (Nat.cast_nonneg j)) zero_lt_one]
    linarith only [ih]

theorem unit_error {a : ℝ} (ha : 0≤a) (x : ℝ) :
    2*(latticeTent a 1 x-a^2)=2*B x-B (x+a)-B (x-a) := by
  let r:=Int.fract a
  let b:=Int.fract x
  have ar : r+(⌊a⌋₊:ℝ)=a := by
    have e:=Int.fract_add_floor a
    rwa [←Int.natCast_floor_eq_floor ha,Int.cast_natCast] at e
  have xb : b+(⌊x⌋:ℝ)=x := Int.fract_add_floor x
  have red:=radius_period (Int.fract_nonneg a) x ⌊a⌋₊
  change latticeTent (r+_) 1 x-_=latticeTent r 1 x-r^2 at red
  rw [ar] at red
  have shift : latticeTent r 1 x=latticeTent r 1 b := by
    conv_lhs => arg 3; rw [←xb]
    simpa only [mul_one] using LegendreP2.Greaves.Wheel.lattice_shift r 1 b ⌊x⌋
  rw [red,shift,small_B (Int.fract_nonneg a) (Int.fract_lt_one a) (Int.fract_nonneg x) (Int.fract_lt_one x)]
  have eqB (y : ℝ) (k : ℤ) : B (y+k)=B y := by simp [B]
  have e0 : B x=B b := by nth_rw 1 [←xb];exact eqB ..
  have ep : B (x+a)=B (b+r) := by
    have t : x+a=(b+r)+((⌊x⌋+(⌊a⌋₊:ℤ):ℤ):ℝ) := by push_cast;linarith only [ar,xb]
    rw [t,eqB]
  have em : B (x-a)=B (b-r) := by
    have t : x-a=(b-r)+((⌊x⌋-(⌊a⌋₊:ℤ):ℤ):ℝ) := by push_cast;linarith only [ar,xb]
    rw [t,eqB]
  rw [e0,ep,em]

private theorem scale {d : ℝ} (hd : 0<d) (a x : ℝ) :
    latticeTent (a*d) d (x*d)=d*latticeTent a 1 x := by
  unfold latticeTent
  rw [←tsum_mul_left]
  apply tsum_congr;intro k
  rw [show (k:ℝ)*d+x*d=((k:ℝ)*1+x)*d by ring,abs_mul,abs_of_pos hd,
    ←sub_mul,mul_comm d (max _ _),max_mul_of_nonneg _ _ hd.le,zero_mul]

private theorem even_shift (a d x : ℝ) : latticeTent a d (-x)=latticeTent a d x := by
  unfold latticeTent
  let f:=fun k : ℤ=>max 0 (a-|(k:ℝ)*d+x|)
  calc
    _ = ∑' k:ℤ,f ((Equiv.neg ℤ) k) := by
      apply tsum_congr;intro k
      simp only [f,Equiv.neg_apply,Int.cast_neg]
      rw [show -(k:ℝ)*d+x= -((k:ℝ)*d+-x) by ring,abs_neg]
    _ = _ := (Equiv.neg ℤ).tsum_eq f

theorem tent_discrepancy {A d : ℝ} (ha : 0<A) (hd : 0<d) (c : ℝ) :
    latticeTent A d (-c)/A-A/d=d/(2*A)*(2*B (c/d)-B ((c+A)/d)-B ((c-A)/d)) := by
  have scaled:=scale hd (A/d) (c/d)
  rw [div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne'] at scaled
  rw [even_shift,scaled,add_div,sub_div,←unit_error (div_nonneg ha.le hd.le)]
  field_simp

/-- Absolutely convergent Bernoulli Fourier series. The zero frequency
vanishes with Lean's convention for division by zero. -/
theorem bernoulli_series (x : ℝ) :
    HasSum (fun k : ℤ=>Bilinear.phase (k*x)/(2*(Real.pi:ℂ)^2*(k:ℂ)^2)) (B x:ℂ) := by
  have h:=hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k:=2) (by decide)
    (Set.mem_Icc.mpr ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩)
  simp only [AddCircle.coe_fract] at h
  have pi0 : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  convert! h.div_const (2*(Real.pi:ℂ)^2) using 1
  · funext k
    rw [fourier_coe_apply]
    simp only [Complex.ofReal_one,div_one,Bilinear.phase,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
    rw [show (2:ℂ)*Real.pi*((k:ℂ)*(x:ℂ))*Complex.I=2*Real.pi*Complex.I*k*x by ring]
    ring
  · norm_num [B,Complex.I_sq,mul_pow]
    field_simp
    ring

private theorem lattice_discrepancy_series {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (c : ℝ) :
    HasSum (fun k : ℤ => (d : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * r) *
      (2 * phase (k * (c / d)) - phase (k * ((c + r) / d)) - phase (k * ((c - r) / d))))
      ((latticeTent r d (-c) / r - (r : ℝ) / d : ℝ) : ℂ) := by
  have h := ((((bernoulli_series (c / d)).mul_left 2).sub
    (bernoulli_series ((c + r) / d))).sub (bernoulli_series ((c - r) / d))).mul_left ((d : ℂ) / (2 * r))
  have eqn := tent_discrepancy (Nat.cast_pos.mpr hr : (0 : ℝ) < r) (Nat.cast_pos.mpr hd : (0 : ℝ) < d) c
  convert! h using 1
  · funext k
    ring
  · have e := congrArg Complex.ofReal eqn
    push_cast at e ⊢
    exact e

private def rawShiftedTent (r A : ℕ) (m : ℤ) : ℝ :=
  max 0 ((r : ℝ) - |(m : ℝ) - ((A : ℝ) + r)|)

private theorem rawShiftedTent_zero {r A : ℕ} {m : ℤ}
    (hout : ¬ ((A : ℤ) < m ∧ m < (A : ℤ) + 2 * (r : ℤ))) :
    rawShiftedTent r A m = 0 := by
  unfold rawShiftedTent
  apply max_eq_left
  by_cases hA : (A : ℤ) < m
  · have hi : (A : ℤ) + 2 * (r : ℤ) ≤ m := le_of_not_gt fun h => hout ⟨hA, h⟩
    have hir : (A : ℝ) + 2 * (r : ℝ) ≤ m := by exact_mod_cast hi
    linarith only [le_abs_self ((m : ℝ) - ((A : ℝ) + r)), hir]
  · have lo : (m : ℝ) ≤ A := by exact_mod_cast le_of_not_gt hA
    linarith only [neg_le_abs ((m : ℝ) - ((A : ℝ) + r)), lo]

/-- The lattice sum of the shifted half tent is exactly its finite mass
over multiples of the modulus. -/
theorem halfTent_divisor_mass {n A d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    let r := halfRadius n
    (∑ m ∈ Ioo A (A + 2 * r), if d ∣ m then halfTent n A m else 0) =
      latticeTent r d (-((A : ℝ) + r)) / r := by
  classical
  intro r
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let f : ℤ → ℝ := fun m => if (d : ℤ) ∣ m then rawShiftedTent r A m else 0
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hinj : Function.Injective (fun k : ℤ => (d : ℤ) * k) :=
    fun _ _ h => mul_left_cancel₀ hd' h
  have hs : Function.support f ⊆ Set.range (fun k : ℤ => (d : ℤ) * k) := by
    intro k hk
    by_contra h
    have hnd : ¬ (d : ℤ) ∣ k := fun ⟨a, ha⟩ => h ⟨a, ha.symm⟩
    exact hk (by simp [f, hnd])
  have hsn : Function.support f ⊆ Set.range (fun m : ℕ => (m : ℤ)) := by
    intro k hk
    refine ⟨k.toNat, Int.toNat_of_nonneg ?_⟩
    by_contra! h
    have hz := rawShiftedTent_zero (r := r) (A := A) (m := k)
      (fun h' => not_lt_of_ge (h.le.trans (Int.natCast_nonneg A)) h'.1)
    exact hk (by simp [f, hz])
  have hout (m : ℕ) (hm : m ∉ Ioo A (A + 2 * r)) : f m = 0 := by
    have hout' : ¬ ((A : ℤ) < (m : ℤ) ∧ (m : ℤ) < (A : ℤ) + 2 * (r : ℤ)) := by
      intro ⟨hleft, hright⟩
      exact hm (mem_Ioo.mpr ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩)
    simp [f, rawShiftedTent_zero hout']
  have e : latticeTent r d (-((A : ℝ) + r)) = ∑ m ∈ Ioo A (A + 2 * r), f m := by
    calc
      _ = ∑' k : ℤ, f ((d : ℤ) * k) := by
        unfold latticeTent
        apply tsum_congr
        intro k
        simp [f, rawShiftedTent, mul_comm, sub_eq_add_neg]
      _ = ∑' k : ℤ, f k := hinj.tsum_eq hs
      _ = ∑' m : ℕ, f m := (Nat.cast_injective (R := ℤ) |>.tsum_eq hsn).symm
      _ = _ := tsum_eq_sum hout
  rw [e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have weight : rawShiftedTent r A m / (r : ℝ) = halfTent n A m := by
    rw [rawShiftedTent, ← max_div_div_right hrr.le, zero_div, sub_div, div_self hrr.ne']
    simp [halfTent, r, Nat.cast_add]
  by_cases h : d ∣ m <;> simp [f, h, weight, Int.natCast_dvd_natCast]

/-- The direct divisor discrepancy used in (D5), with the half-tent radius. -/
theorem halfTent_discrepancy_bound {n A d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    let r := halfRadius n
    |(∑ m ∈ Ioo A (A + 2 * r), if d ∣ m then halfTent n A m else 0) - (r : ℝ) / d| ≤
      min 1 ((d : ℝ) / (4 * r)) := by
  intro r
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  rw [halfTent_divisor_mass hn hd]
  exact latticeTent_discrepancy (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hd) _

/-- The absolutely convergent Fourier series of the actual half-interval
divisor discrepancy, with the center at A + floor(n/2). -/
theorem halfTent_discrepancy_series {n A d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    let r := halfRadius n
    let c := (A : ℝ) + r
    HasSum (fun k : ℤ => (d : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * r) *
      (2 * phase (k * (c / d)) - phase (k * ((c + r) / d)) - phase (k * ((c - r) / d))))
      (((∑ m ∈ Ioo A (A + 2 * r), if d ∣ m then halfTent n A m else 0) - (r : ℝ) / d : ℝ) : ℂ) := by
  intro r c
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  rw [halfTent_divisor_mass hn hd]
  exact lattice_discrepancy_series hr hd c

open MeasureTheory intervalIntegral

private theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1;push_cast;ring

private theorem phase_zero : phase 0=1 := by simp [phase]

private def freq (u : ℝ) : ℂ := 2*Real.pi*Complex.I*u

private theorem freq_ne {u : ℝ} (h : u≠0) : freq u≠0 := by
  unfold freq;apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr h)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem integral_phase {u : ℝ} (h : u≠0) :
    (∫ t in (0:ℝ)..1,phase (u*t))=(phase u-1)/freq u := by
  have e:=integral_exp_mul_complex (a:=0) (b:=1) (freq_ne h)
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero] at e
  convert! e using 1
  · apply intervalIntegral.integral_congr;intro t _
    unfold phase freq;push_cast;congr 1;ring
  · unfold phase freq;push_cast;congr 3;ring

/-- Averaging a reciprocal phase over two unit intervals gives the triangular
window; the difference of the two variables has density 1−|s|. -/
theorem average_phase (x : ℝ) {u : ℝ} (hu : u≠0) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,phase (x+u*(s-t))) =
      (2*phase x-phase (x+u)-phase (x-u))/(4*(Real.pi:ℂ)^2*(u:ℂ)^2) := by
  have inside (s t : ℝ) : phase (x+u*(s-t))=phase x*phase (u*s)*phase (-u*t) := by
    rw [←phase_add,←phase_add];congr 1;ring
  simp_rw [inside,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_phase hu,integral_phase (neg_ne_zero.mpr hu)]
  have neg : freq (-u) = -freq u := by simp [freq]
  have pair : phase u*phase (-u)=1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  rw [neg,phase_add,sub_eq_add_neg x u,phase_add]
  unfold freq
  have pi0 : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have u0 : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [pi0,u0,Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  linear_combination (norm:=ring_nf) -4*(phase x)*pair

def halfTentHighMode (n d : ℕ) (c : ℝ) (k : ℤ) :=
  (d:ℂ)/(4*(Real.pi:ℂ)^2*(k:ℂ)^2*n)*
    (2*phase (k*(c/d))-phase (k*((c+n)/d))-phase (k*((c-n)/d)))

def halfTentLowMode (n d : ℕ) (c : ℝ) (k : ℤ) :=
  (n:ℂ)/d*(∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,phase (k*((c+n*(s-t))/d)))

theorem halfTent_low_eq_high {n d : ℕ} (hn : 0<n) (hd : 0<d) (c : ℝ) {k : ℤ} (hk : k≠0) :
    halfTentLowMode n d c k=halfTentHighMode n d c k := by
  have u0 : (k:ℝ)*n/d≠0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hn.ne')) (Nat.cast_ne_zero.mpr hd.ne')
  unfold halfTentLowMode halfTentHighMode
  simp_rw [show ∀s t : ℝ,(k:ℝ)*((c+n*(s-t))/d)=k*(c/d)+(k*n/d)*(s-t) by intros;ring]
  rw [average_phase _ u0]
  rw [show (k:ℝ)*(c/d)+k*n/d=k*((c+n)/d) by ring,show (k:ℝ)*(c/d)-k*n/d=k*((c-n)/d) by ring]
  push_cast
  have nn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have dd : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

/-- The small and large frequency representations can be selected
independently for each mode of the actual finite half-tent sum. -/
theorem halfTent_mixed_series {n A d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (useLow : ℤ → Prop) [DecidablePred useLow] :
    let r := halfRadius n
    let c := (A : ℝ) + r
    HasSum (fun k : ℤ =>
      if k ≠ 0 ∧ useLow k then halfTentLowMode r d c k else halfTentHighMode r d c k)
      (((∑ m ∈ Ioo A (A + 2 * r), if d ∣ m then halfTent n A m else 0) - (r : ℝ) / d : ℝ) : ℂ) := by
  intro r c
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  have eqn (k : ℤ) :
      (if k ≠ 0 ∧ useLow k then halfTentLowMode r d c k else halfTentHighMode r d c k) =
        halfTentHighMode r d c k := by
    split_ifs with h
    · exact halfTent_low_eq_high hr hd c h.1
    · rfl
  simp only [eqn]
  exact halfTent_discrepancy_series hn hd

end

end OppermannP2
