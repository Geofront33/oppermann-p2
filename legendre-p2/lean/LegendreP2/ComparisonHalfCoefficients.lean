module

public import LegendreP2.Comparison
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace LegendreP2.Comparison.Half
open Finset Complex
noncomputable section
set_option maxHeartbeats 600000

variable {D : ℕ} [NeZero D]

def coeff (D : ℕ) [NeZero D] (k : ZMod (2*D)) : ℂ :=
  (∑t∈range D, ZMod.stdAddChar ((t:ZMod (2*D))*k))/(2*(D:ℂ))

theorem character_unit (k : ZMod (2*D)) : ‖ZMod.stdAddChar k‖=1 := by
  exact Circle.norm_coe _

private theorem char_pow (t : ℕ) (k : ZMod (2*D)) :
    ZMod.stdAddChar ((t:ZMod (2*D))*k)=(ZMod.stdAddChar k)^t := by
  rw [←nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

private theorem char_half : ZMod.stdAddChar (D:ZMod (2*D))=(-1:ℂ) := by
  have dn : (D:ℂ)≠0:=by exact_mod_cast NeZero.ne D
  have val:=ZMod.stdAddChar_coe (N:=2*D) (D:ℤ)
  push_cast at val
  rw [val,show (2:ℂ)*↑Real.pi*I*D/(2*D)=↑Real.pi*I by field_simp,exp_pi_mul_I]

theorem coeff_zero : coeff D 0=1/2 := by
  have dn : (D:ℂ)≠0:=by exact_mod_cast NeZero.ne D
  simp [coeff]
  field_simp

private theorem nontrivial (k : ℕ) (hk : 0<k) (lt : k<2*D) :
    ZMod.stdAddChar (k:ZMod (2*D))≠1 := by
  intro h
  have eq : (k:ZMod (2*D))=0 := ZMod.injective_stdAddChar (N:=2*D)
    (h.trans (AddChar.map_zero_eq_one _).symm)
  have v:=congrArg ZMod.val eq
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt lt,hk.ne'] at v

private theorem relation (k : ℕ) :
    coeff D (k:ZMod (2*D))*(ZMod.stdAddChar (k:ZMod (2*D))-1) =
    ((-1:ℂ)^k-1)/(2*D) := by
  have top : (ZMod.stdAddChar (k:ZMod (2*D)))^D=(-1:ℂ)^k := by
    calc
      _=ZMod.stdAddChar ((D:ZMod (2*D))*(k:ZMod (2*D))):=(char_pow ..).symm
      _=ZMod.stdAddChar ((k:ZMod (2*D))*(D:ZMod (2*D))):=congrArg _ (mul_comm _ _)
      _=_:=by rw [char_pow,char_half]
  unfold coeff
  simp_rw [char_pow]
  rw [div_mul_eq_mul_div,geom_sum_mul,top]

theorem even_zero {k : ℕ} (hk : 0<k) (lt : k<2*D) (even : Even k) :
    coeff D (k:ZMod (2*D))=0 := by
  have h:=relation (D:=D) k
  rw [even.neg_one_pow,sub_self,zero_div] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (nontrivial k hk lt))

private theorem chord {k : ℕ} (lo : 0<k) (hi : k≤D) :
    2*(k:ℝ)/D≤‖ZMod.stdAddChar (k:ZMod (2*D))-1‖ := by
  have dn : (0:ℝ)<D:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have kR : (k:ℝ)≤D:=by exact_mod_cast hi
  have val:=ZMod.stdAddChar_coe (N:=2*D) (k:ℤ)
  push_cast at val
  rw [val,show (2:ℂ)*↑Real.pi*I*k/(2*D)=I*↑(Real.pi*(k:ℝ)/D) by push_cast;ring,
    norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have h:=Real.le_sin_mul (x:=(k:ℝ)/D) (by positivity) ((div_le_one dn).mpr kR)
  have arg : Real.pi/2*((k:ℝ)/D)=Real.pi*k/D/2:=by ring
  rw [arg] at h
  calc
    _=2*((k:ℝ)/D):=by ring
    _≤2*Real.sin (Real.pi*k/D/2):=by linarith
    _≤_:=le_abs_self _

theorem low_bound {k : ℕ} (lo : 0<k) (hi : k≤D) :
    ‖coeff D (k:ZMod (2*D))‖≤1/(2*(k:ℝ)) := by
  have kR : (0:ℝ)<k:=by exact_mod_cast lo
  have dR : (0:ℝ)<D:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h:=congrArg norm (relation (D:=D) k)
  have num : ‖(-1:ℂ)^k-1‖≤2 := (norm_sub_le ..).trans (by norm_num)
  simp only [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_ofNat] at h
  have bound:=mul_le_mul_of_nonneg_left (chord lo hi) (norm_nonneg (coeff D (k:ZMod (2*D))))
  apply (le_div_iff₀ (by positivity : 0<2*(k:ℝ))).mpr
  have red : ‖coeff D (k:ZMod (2*D))‖*(2*k/D)≤2/(2*D) :=
    bound.trans (h.le.trans (div_le_div_of_nonneg_right num (by positivity)))
  have e:= (div_le_div_iff₀ dR (by positivity : 0<2*(D:ℝ))).mp
    (show ‖coeff D (k:ZMod (2*D))‖*(2*k)/D≤2/(2*D) by simpa only [mul_div_assoc] using red)
  nlinarith [mul_pos dR (show (0:ℝ)<2 by norm_num)]

theorem reflected (k : ZMod (2*D)) : ‖coeff D (-k)‖=‖coeff D k‖ := by
  have conjugated : coeff D (-k)=star (coeff D k) := by
    unfold coeff
    simp only [mul_neg,AddChar.map_neg_eq_inv,map_div₀,map_sum,map_mul,map_natCast,map_ofNat,
      star_div₀,star_sum,star_mul',star_natCast,star_ofNat]
    congr 1
    apply sum_congr rfl
    intro i _
    exact Complex.inv_eq_conj (character_unit _)
  rw [conjugated,norm_star]

end
end LegendreP2.Comparison.Half
