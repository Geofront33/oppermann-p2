module

public import LegendreP2.DyadicMarkedRectangle
public import LegendreP2.GreavesWheelPeriod
public import LegendreP2.Bilinear
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

namespace LegendreP2.TentFourier
open Finset
noncomputable section

def B (x : ℝ) : ℝ := bernoulliFun 2 (Int.fract x)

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
    simp only [p,m,if_true,if_false,max_def] <;> split_ifs <;> linarith

private theorem radius_period {a : ℝ} (ha : 0≤a) (x : ℝ) (j : ℕ) :
    latticeTent (a+j) 1 x-(a+j)^2=latticeTent a 1 x-a^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [←add_assoc,Greaves.Wheel.lattice_period (add_nonneg ha (Nat.cast_nonneg j)) zero_lt_one]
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
    simpa only [mul_one] using Greaves.Wheel.lattice_shift r 1 b ⌊x⌋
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

/-- High-frequency representation used on the two dyadic axes, with the
original center and both window endpoints. -/
theorem discrepancy_series {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    let c:=(n:ℝ)^2+n
    HasSum (fun k : ℤ=>(d:ℂ)/(4*(Real.pi:ℂ)^2*(k:ℂ)^2*n)*
      (2*Bilinear.phase (k*(c/d))-Bilinear.phase (k*((c+n)/d))-Bilinear.phase (k*((c-n)/d))))
      (DyadicBlockMachine.discrepancy n d:ℂ) := by
  dsimp only
  let c:=(n:ℝ)^2+n
  have h:=((((bernoulli_series (c/d)).mul_left 2).sub (bernoulli_series ((c+n)/d))).sub
    (bernoulli_series ((c-n)/d))).mul_left ((d:ℂ)/(2*n))
  have eqn:=tent_discrepancy (Nat.cast_pos.mpr hn : (0:ℝ)<n) (Nat.cast_pos.mpr hd : (0:ℝ)<d) c
  change latticeTent n d (-c)/n-(n:ℝ)/d=_ at eqn
  rw [DyadicBlockMachine.discrepancy,DyadicBlockMachine.tentMass,WindowMass.divisor_mass hd]
  convert! h using 1
  · funext k
    dsimp only [c]
    ring
  · have e := congrArg Complex.ofReal eqn
    push_cast at e ⊢
    exact e

end
end LegendreP2.TentFourier
