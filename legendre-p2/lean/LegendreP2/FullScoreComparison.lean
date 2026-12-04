module

public import LegendreP2.ComparisonHalf
public import LegendreP2.FullScoreCuts
public import LegendreP2.FullScoreEnvelope

@[expose] public section

namespace LegendreP2.FullScore
open Comparison Real
noncomputable section
variable {α β : Type*}

def IntCut.formula (c : IntCut α β) : Formula α β :=
  if c.flipped then Half.less c.bound (fun i=>c.bound-c.left i) (fun j=>c.bound-c.right j)
  else Half.less c.bound c.left c.right

theorem IntCut.formula_value (c : IntCut α β) (i : α) (j : β) :
    c.formula.value i j=c.mask i j := by
  have l:=c.left_le i
  have r:=c.right_le j
  cases flip : c.flipped with
  | false=>simp [formula,IntCut.mask,flip,Half.less_value _ _ _ _ _ l r]
  | true=>
    simp only [formula,IntCut.mask,flip,if_true]
    rw [Half.less_value _ _ _ i j (Nat.sub_le ..) (Nat.sub_le ..)]
    congr 1
    exact propext (by omega)

theorem IntCut.formula_cost (c : IntCut α β) :
    c.formula.cost≤1.5+log ((c.bound:ℝ)+1)/2 := by
  unfold formula
  split <;> exact Half.less_cost _ _ _

theorem ordinary_cut_cost {L : ℝ} {A : ℕ} (hL : 2500≤L) (cap : A≤⌈exp (0.124*L)⌉₊+1) :
    1.5+log ((A:ℝ)+1)/2≤0.064*L := by
  have up : (A:ℝ)≤(⌈exp (0.124*L)⌉₊:ℝ)+1:=by exact_mod_cast cap
  have ce:=Nat.ceil_lt_add_one (exp_pos (0.124*L)).le
  have big : 1≤exp (0.124*L):=one_le_exp (by linarith)
  have argument : (A:ℝ)+1≤4*exp (0.124*L):=by linarith
  have bound:=log_le_log (by positivity : 0<(A:ℝ)+1) argument
  rw [log_mul (by norm_num) (exp_ne_zero _),log_exp,show (4:ℝ)=2^2 by norm_num,log_pow] at bound
  linarith only [bound,log_two_lt_d9,hL]

theorem level_cut_cost {L : ℝ} {A : ℕ} (hL : 2500≤L)
    (cap : A≤⌊(11/20:ℝ)*L/(log 2/4)⌋₊+2) : 1.5+log ((A:ℝ)+1)/2≤comparisons L := by
  have d : 0<log 2/4:=by positivity
  have up : (A:ℝ)≤(⌊(11/20:ℝ)*L/(log 2/4)⌋₊:ℝ)+2:=by exact_mod_cast cap
  have l : 0≤L:=by linarith
  have floor_:=Nat.floor_le (show 0≤(11/20:ℝ)*L/(log 2/4) by positivity)
  have slope : (11/20:ℝ)/(log 2/4)≤3.2:=(div_le_iff₀ d).mpr (by linarith only [log_two_gt_d9])
  have lim:=mul_le_mul_of_nonneg_right slope l
  rw [div_mul_eq_mul_div] at lim
  have arg : (A:ℝ)+1≤4*L:=by linarith
  unfold comparisons
  linarith only [log_le_log (by positivity : 0<(A:ℝ)+1) arg]

end
end LegendreP2.FullScore
