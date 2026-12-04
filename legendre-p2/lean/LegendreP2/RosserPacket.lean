module

public import LegendreP2.RosserGroupBudget
public import LegendreP2.DyadicBlockCoefficients

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

def Q : ℕ := 2^48
def frac (a : ℕ) : ℝ := (a:ℝ)/Q
structure Packet where
  ell : ℕ→ℕ
  fail : ℕ→ℕ
  rho : ℕ
  tail : Bool

structure Packet.Sound (c : Packet) (B : Finset ℕ) : Prop where
  prime : ∀p∈B,p.Prime
  mass : (∑p∈B,(p:ℝ)⁻¹)≤1
  base : c.ell 0=Q
  coeff : ∀i, i≤18 → BlockSieve.coeff B i≤frac (c.ell i)
  failure : ∀i, i<18 → remainder B i≤frac (c.fail (i+1))
  product : (V B)⁻¹≤frac c.rho
  finite : c.tail=false → B.card≤18

private def rat (x : ℝ) := 1+x+3*x^2/(2*(3-x))

private theorem exp_ratio {h : ℝ} (hp:0≤h) (hs:h<1) : Real.exp h≤rat h := by
  let g (x:ℝ):=rat x*Real.exp (-x)
  have deriv (x : ℝ) (hx:x≤h) :
      HasDerivAt g (x^3/(2*(3-x)^2)*Real.exp (-x)) x := by
    have nz : 2*(3-x)≠0 := by linarith
    have d:=hasDerivAt_id x
    have num:=(d.pow 2).const_mul (3:ℝ)
    have den:HasDerivAt (fun y:ℝ=>2*(3-y)) (2*(-1)) x := by simpa using (d.const_sub 3).const_mul 2
    have r := ((d.const_add 1).add (num.div den nz)).mul ((d.neg).exp)
    refine r.congr_deriv ?_
    simp only [Pi.add_apply,Pi.div_apply,Pi.neg_apply,Pi.pow_apply,id_eq]
    field_simp [show 3-x≠0 by linarith]
    ring
  have mono:MonotoneOn g (Set.Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun x hx=>(deriv x hx.2).continuousAt.continuousWithinAt
    · exact fun x hx=>(deriv x (interior_subset hx).2).differentiableAt.differentiableWithinAt
    · intro x hx;have bound:=interior_subset hx
      rw [(deriv x bound.2).deriv];positivity [bound.1]
  have one:=mono (by exact ⟨le_rfl,hp⟩) (by exact ⟨hp,le_rfl⟩) hp
  change rat 0*Real.exp (-0)≤rat h*Real.exp (-h) at one
  norm_num [rat] at one
  rw [Real.exp_neg,←div_eq_mul_inv] at one
  exact (by simpa [rat] using (le_div_iff₀ (Real.exp_pos h)).mp one)

theorem product_upper {B : Finset ℕ} {X : ℕ} (hx : 2≤X) (low : ∀p∈B,X≤p)
    {h : ℝ} (hp:0≤h) (hs:h<1)
    (budget : (∑p∈B,(p:ℝ)⁻¹)*X/((X:ℝ)-1)≤h) :
    (V B)⁻¹≤1+h+3*h^2/(2*(3-h)) := by
  let f (p : ℕ) := (p:ℝ)⁻¹*((X:ℝ)/((X:ℝ)-1))
  have xp:1<(X:ℝ):=by exact_mod_cast (by omega : 1<X)
  have one (p : ℕ) (mem:p∈B) : (1-(p:ℝ)⁻¹)⁻¹≤Real.exp (f p) := by
    have pl : (X:ℝ)≤p:=by exact_mod_cast low p mem
    have pp : 1<(p:ℝ):=xp.trans_le pl
    have idn : (1-(p:ℝ)⁻¹)⁻¹=1+1/((p:ℝ)-1) := by
      rw [show 1-(p:ℝ)⁻¹=((p:ℝ)-1)/p by field_simp,inv_div,one_add_div (by linarith : (p:ℝ)-1≠0)]
      congr 1;ring
    rw [idn]
    apply le_trans _ (Real.add_one_le_exp (f p))
    unfold f;rw [add_comm];gcongr
    calc
      1/((p:ℝ)-1) = (p:ℝ)⁻¹*((p:ℝ)/((p:ℝ)-1)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith only [pl]
  calc
    (V B)⁻¹ = ∏p∈B,(1-(p:ℝ)⁻¹)⁻¹ := by rw [V,Finset.prod_inv_distrib]
    _ ≤ ∏p∈B,Real.exp (f p) := by
      apply prod_le_prod₀ _ one
      intro p mem
      have pp:1<(p:ℝ):=xp.trans_le (by exact_mod_cast low p mem)
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ pp.le))
    _ = Real.exp (∑p∈B,f p) := (Real.exp_sum ..).symm
    _ ≤ Real.exp h := by
      apply Real.exp_le_exp.mpr
      unfold f;rw [←sum_mul,←mul_div_assoc];exact budget
    _ ≤ _ := exp_ratio hp hs

end
end LegendreP2.Rosser.Groups
