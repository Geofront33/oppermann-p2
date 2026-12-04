module

public import LegendreP2.CompletePrimeMass
public import LegendreP2.JournalVolume
public import LegendreP2.SquareLoss
public import LegendreP2.FullScoreEnvelope

@[expose] public section

namespace LegendreP2.FullScore
open Finset BlockSieve Cutpoints Real
noncomputable section

theorem density {C L : ℝ} (hd : Dusart56 C) (hL : 2500 ≤ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Real.exp (0.124*L)) : 4/L < V P :=
  JournalVolume.exponential hd hL P hp

/-- A rational Taylor term at 2500 bounds both square-factor costs. -/
theorem exponential_loss {L : ℝ} (hl : 2500≤L) : L*exp (-(0.024*L))<1/1000000 := by
  have lp : 0<L:=by linarith
  have tay:=Real.pow_div_factorial_le_exp (0.024*L) (by positivity) 8
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat] at tay
  have power:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2500) hl 7
  have strict : 1000000*L<(0.024*L)^8/40320 := by
    apply (lt_div_iff₀ (by norm_num)).mpr
    nlinarith only [mul_pos lp (show 0<(0.024:ℝ)^8*L^7-40320000000 by linarith only [power])]
  rw [show (3/125:ℝ)=0.024 by norm_num] at tay
  have out:=strict.trans_le tay
  rw [exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [out]

theorem squarefree_exceptions {C : ℝ} (hd : Dusart56 C) {n : ℕ} (hn : 2 ≤ n)
    (hlog : 2500 ≤ Real.log ((n^2+2*n:ℕ):ℝ)) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Real.exp (0.124*Real.log ((n^2+2*n:ℕ):ℝ)))
    (hi : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2)
    (hr : ∀ m ∈ S, ∀ p : ℕ, p.Prime → p ∣ m →
      Real.exp (0.124*Real.log ((n^2+2*n:ℕ):ℝ)) ≤ p)
    (hs : ∀ m ∈ S, ¬Squarefree m) :
    (S.card:ℝ)/(2*n*V P) < 0.000001 := by
  let X : ℝ := (n^2+2*n:ℕ)
  let L := Real.log X
  let z := Real.exp (0.124*L)
  let H := 2*(n:ℝ)
  have hx : 0 < X := by dsimp [X]; positivity
  have hl : 2500 ≤ L := hlog
  have lp : 0 < L := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have zv : 2 ≤ z := by
    exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by linarith))
  have density : 4/L < V P := FullScore.density hd hlog P hp
  have vp : 0 < V P := (div_pos (by norm_num) lp).trans density
  have card := SquareLoss.rough_nonsquarefree_card (by linarith : 1 < z) S hi hr hs
  have root : Real.sqrt X ≤ H := by
    apply Real.sqrt_le_iff.mpr ⟨hH.le,?_⟩
    dsimp [X,H]; push_cast
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have factor : X^(1/3:ℝ) ≤ Real.sqrt X / z := by
    dsimp only [z,L]
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx,←Real.exp_sub,Real.exp_le_exp]
    change L*(1/3) ≤ L*(1/2)-0.124*L
    linarith only [lp]
  have sq : X^(1/3:ℝ) ≤ H/z := factor.trans (div_le_div_of_nonneg_right root (by linarith))
  have a : H/(z-1) ≤ 2*H/z := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [mul_nonneg hH.le (sub_nonneg.mpr zv)]
  change (S.card:ℝ) ≤ H/(z-1)+2*X^(1/3:ℝ) at card
  have upper : (S.card:ℝ) ≤ 4*H/z := by
    calc
      _ ≤ _ := card
      _ ≤ 2*H/z+2*(H/z) := add_le_add a (mul_le_mul_of_nonneg_left sq (by norm_num))
      _ = _ := by ring
  have normed : (S.card:ℝ)/(H*V P) ≤ L/z := by
    apply (div_le_iff₀ (mul_pos hH vp)).mpr
    apply upper.trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have scaled := mul_le_mul_of_nonneg_right ((div_le_iff₀ lp).mp density.le) hH.le
    linear_combination scaled
  apply normed.trans_lt
  rw [show (0.000001:ℝ) = 1/1000000 by norm_num, div_eq_mul_inv]
  calc
    _ = L*exp (-(0.124*L)) := by rw [exp_neg]
    _ ≤ L*exp (-(0.024*L)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) lp.le
    _ < _ := exponential_loss hl


end
end LegendreP2.FullScore
