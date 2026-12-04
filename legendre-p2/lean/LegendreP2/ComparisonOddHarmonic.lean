module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace LegendreP2.Comparison.Half
open Finset Real
noncomputable section

def oddMass (k : ℕ) : ℝ := if k%2=1 then 1/(k:ℝ) else 0
theorem oddMass_nonneg (k : ℕ) : 0≤oddMass k := by unfold oddMass;split <;> positivity

private theorem jump (t : ℕ) :
    1/(2*(t:ℝ)+3)≤(log (2*t+3)-log (2*t+1))/2 := by
  have a : (0:ℝ)<2*t+1:=by positivity
  have b : (0:ℝ)<2*t+3:=by positivity
  have h:=one_sub_inv_le_log_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne',inv_div] at h
  have eq : (1:ℝ)-(2*t+1)/(2*t+3)=2/(2*t+3) := by field_simp;ring
  rw [eq,show (2:ℝ)/(2*t+3)=2*(1/(2*t+3)) by ring] at h
  linarith only [h]

private theorem odd_end (t : ℕ) :
    (∑j∈range (2*t+1),oddMass (j+1))≤1+log (2*(t:ℝ)+1)/2 := by
  induction t with
  | zero=>norm_num [oddMass]
  | succ t ih=>
    rw [show 2*(t+1)+1=(2*t+1)+1+1 by omega,sum_range_succ,sum_range_succ]
    have even : oddMass (2*t+1+1)=0:=by simp [oddMass,show (2*t+1+1)%2=0 by omega]
    have odd : oddMass (2*t+1+1+1)=1/(2*(t:ℝ)+3):=by
      rw [oddMass,if_pos (by omega)];push_cast;ring
    rw [even,odd,add_zero]
    push_cast
    rw [show 2*((t:ℝ)+1)+1=2*t+3 by ring]
    linarith only [ih,jump t]

theorem odd_harmonic {D : ℕ} (pos : 0<D) :
    (∑j∈range D,oddMass (j+1))≤1+log (D:ℝ)/2 := by
  by_cases odd : D%2=1
  · have form : D=2*(D/2)+1:=by omega
    conv_lhs=>rw [form]
    have cast : (D:ℝ)=2*(↑(D/2):ℝ)+1:=by exact_mod_cast form
    rw [cast];exact odd_end _
  · let t:=(D-1)/2
    have form : D=(2*t+1)+1:=by dsimp [t];omega
    conv_lhs=>rw [form,sum_range_succ]
    rw [show oddMass (2*t+1+1)=0 by simp [oddMass,show (2*t+1+1)%2=0 by omega],add_zero]
    have cmp : 2*(t:ℝ)+1≤D:=by exact_mod_cast (show 2*t+1≤D by omega)
    have logs:=Real.log_le_log (by positivity : (0:ℝ)<2*t+1) cmp
    linarith only [odd_end t,logs]

end
end LegendreP2.Comparison.Half
