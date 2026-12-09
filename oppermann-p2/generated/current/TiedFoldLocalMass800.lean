import TiedFoldEulerMass
import TiedFoldPrimeTail

/-! A common lower edge on every prime of a fold divisor gives a
local Euler-product bound. It is stronger than a bound on the divisor alone. -/
namespace OppermannP2.TiedFoldLocalMass800

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (reciprocalRadius reciprocalRadius_antitone)
open TiedFoldPrimeTail (prime_power_finset_tail)
open ScoreSieveCoprime (squarefree_fold_mass)
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates
open scoped Classical

noncomputable section

/-- Round a positive real prime cutoff down by less than one. This
keeps the same logarithmic loss at every larger height. -/
theorem integer_edge {a : ℝ} (a10 : 10 ≤ a) :
    ∃ A : ℕ, 2 ≤ A ∧ (A:ℝ) < exp a ∧ exp (a-0.002) ≤ (A:ℝ) := by
  let Y := exp a
  let C := ⌈Y⌉₊
  let A := C-1
  have Y0 : 0 < Y := exp_pos _
  have Ybig : 16384 ≤ Y := by
    rw [←exp_log (show (0:ℝ)<16384 by norm_num),show (16384:ℝ)=2^14 by norm_num,log_pow]
    exact exp_le_exp.mpr (by norm_num; linarith only [a10,Real.log_two_lt_d9])
  have c : 1 ≤ C := Nat.ceil_pos.mpr Y0
  have read : (A:ℝ)=(C:ℝ)-1 := by unfold A; rw [Nat.cast_sub c,Nat.cast_one]
  have yC : Y ≤ (C:ℝ) := Nat.le_ceil Y
  have strict : (C:ℝ) < Y+1 := Nat.ceil_lt_add_one Y0.le
  have above : Y-1 ≤ (A:ℝ) := by rw [read]; linarith only [yC]
  have ratio : (0.999:ℝ)*Y ≤ A := by linarith only [Ybig,above]
  have padding : exp (-0.002) ≤ (0.999:ℝ) := by
    rw [exp_neg,←one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [add_one_le_exp (0.002:ℝ)])
  refine ⟨A,by exact_mod_cast (show (2:ℝ) ≤ A by linarith only [above,Ybig]),?_,?_⟩
  · rw [read]
    linarith only [strict]
  · rw [sub_eq_add_neg,exp_add]
    exact (mul_le_mul_of_nonneg_left padding Y0.le).trans (by rw [mul_comm]; exact ratio)

/-- Closed real prime intervals share the finite Abel estimate at the
rounded endpoint. The cut-dependent decay stays available to callers. -/
theorem prime_tail {a d : ℝ} (a10 : 10 ≤ a) (dp : 0 < d) (theta : Theta4) (S : Finset ℕ)
    (above : ∀ p∈S,p.Prime ∧ exp a ≤ (p:ℝ)) :
    (∑ p∈S,(p:ℝ)^(-d-1)) ≤ exp (-d*a)*
      (exp (0.002*d)*(reciprocalRadius 9.998+1/(d*9.998))) := by
  obtain ⟨A,Ap,Ahi,Alo⟩ := integer_edge a10
  have A0 : (0:ℝ)<A := Nat.cast_pos.mpr ((by decide : 0<2).trans_le Ap)
  have ALog : a-0.002 ≤ log (A:ℝ) := (le_log_iff_exp_le A0).mpr Alo
  have cut : 9.998 ≤ log (A:ℝ) := by linarith only [a10,ALog]
  have bound := prime_power_finset_tail theta Ap ((by norm_num : (4:ℝ) ≤ 9.998).trans cut) dp S
    (fun p hp => ⟨(above p hp).1,Nat.cast_lt.mp (Ahi.trans_le (above p hp).2)⟩)
  have rad := reciprocalRadius_antitone (by norm_num : (0:ℝ)<9.998) cut
  have inv := one_div_le_one_div_of_le (by positivity : 0 < d*9.998)
    (mul_le_mul_of_nonneg_left cut dp.le)
  have pre : (A:ℝ)^(-d) ≤ exp (-d*a)*exp (0.002*d) := by
    have h := rpow_le_rpow_of_nonpos (exp_pos _) Alo (neg_nonpos.mpr dp.le)
    refine h.trans_eq ?_
    rw [rpow_def_of_pos (exp_pos _),log_exp,←exp_add]
    congr 1
    ring
  have R0 : 0 ≤ reciprocalRadius (log (A:ℝ)) := by
    have logp := (by norm_num : (0:ℝ)<9.998).trans_le cut
    unfold reciprocalRadius integralRadius
    positivity
  refine bound.trans ?_
  calc
    _ ≤ (exp (-d*a)*exp (0.002*d))*(reciprocalRadius 9.998+1/(d*9.998)) :=
      mul_le_mul pre (add_le_add rad inv) (by positivity [R0]) (by positivity)
    _ = _ := by ring

private theorem exp_near_one {x : ℝ} (_x0 : 0 ≤ x) (xcap : x ≤ 0.0025) :
    exp x ≤ 1.003 := by
  refine ((exp_le_exp.mpr xcap).trans (exp_le_two_add_div_two_sub (by norm_num) (by norm_num))).trans ?_
  norm_num

theorem prime_three_halves {a : ℝ} (a10 : 10 ≤ a) (theta : Theta4) (S : Finset ℕ)
    (above : ∀ p∈S,p.Prime ∧ exp a ≤ (p:ℝ)) :
    (∑ p∈S,(p:ℝ)^(-(3/2):ℝ)) ≤ 0.208*exp (-a/2) := by
  have b := prime_tail a10 (d:=1/2) (by norm_num) theta S above
  rw [show (-(1/2)-1:ℝ)=-(3/2) by norm_num,show -(1/2:ℝ)*a=-a/2 by ring] at b
  refine b.trans ?_
  have c := mul_le_mul_of_nonneg_right (exp_near_one (by norm_num : (0:ℝ) ≤ 0.002*(1/2))
    (by norm_num)) (by unfold reciprocalRadius integralRadius; positivity :
      0 ≤ reciprocalRadius 9.998+1/((1/2:ℝ)*9.998))
  have paid := c.trans (by norm_num [reciprocalRadius,integralRadius] :
    1.003*(reciprocalRadius 9.998+1/((1/2:ℝ)*9.998)) ≤ 0.208)
  simpa only [mul_comm (0.208:ℝ)] using mul_le_mul_of_nonneg_left paid (exp_pos _).le

private theorem exponential_small {a : ℝ} (a10 : 10 ≤ a) : exp (-a/2) ≤ 0.01 := by
  have atFive : (100:ℝ) ≤ exp 5 := by
    have head : (128:ℝ) ≤ exp 5 := by
      rw [←exp_log (show (0:ℝ)<128 by norm_num),show (128:ℝ)=2^7 by norm_num,log_pow]
      exact exp_le_exp.mpr (by norm_num; linarith only [Real.log_two_lt_d9])
    exact (by norm_num : (100:ℝ) ≤ 128).trans head
  have hi := atFive.trans (exp_le_exp.mpr (by linarith only [a10] : (5:ℝ) ≤ a/2))
  rw [show -a/2=-(a/2) by ring,exp_neg,←one_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [hi])

/-- In a supported fold box the product can be much larger than its
lowest prime. Charging all its primes at the local edge preserves the
squarefree product structure without summing over unrestricted integers. -/
theorem divisor_three_halves {a : ℝ} (a10 : 10 ≤ a) (theta : Theta4) (E : Finset ℕ)
    (nonidentity : 1 ∉ E) (squarefree : ∀ e∈E,Squarefree e)
    (above : ∀ e∈E,∀ p∈e.primeFactors,exp a ≤ (p:ℝ)) :
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)) ≤ 0.21*exp (-a/2) := by
  let S := E.biUnion Nat.primeFactors
  let P : ℝ := 0.208*exp (-a/2)
  have P0 : 0 ≤ P := by unfold P; positivity
  have Pcap : P ≤ 0.00208 := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_left (exponential_small a10) (by norm_num : (0:ℝ)≤0.208)]
  have bound := squarefree_fold_mass (S:=S) nonidentity squarefree
    (fun e he p hp => mem_biUnion.mpr ⟨e,he,hp⟩) (P:=P)
    (prime_three_halves a10 theta S (fun p hp => by
      obtain ⟨e,he,pe⟩ := mem_biUnion.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors pe,above e he p pe⟩))
    (by linarith only [Pcap] : P<2)
  refine bound.trans ?_
  apply (div_le_iff₀ (show 0 < 2-P by linarith only [Pcap])).mpr
  have tail := mul_le_mul_of_nonneg_right Pcap (exp_pos (-a/2)).le
  unfold P at tail ⊢
  nlinarith only [tail,exp_pos (-a/2)]

#print axioms integer_edge
#print axioms prime_tail
#print axioms divisor_three_halves

end
end OppermannP2.TiedFoldLocalMass800
