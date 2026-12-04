module

public import LegendreP2.DyadicRosserModuli

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve
open scoped Classical
noncomputable section

private theorem reciprocal_value (xs : List ℕ) :
    (xs.map (fun p : ℕ=> -(p:ℝ)⁻¹)).prod = (-1:ℝ)^xs.length/(xs.prod:ℝ) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,ih,pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring

/-- The model density is the upper Rosser polynomial evaluated on the true
reciprocals. The corresponding signed coefficients also occur in the tent error. -/
theorem upper_model (ss : List Rosser.SieveStep) (pr : ∀v∈ss,v.prime.Prime)
    (nd : (ss.map Rosser.SieveStep.prime).Nodup) (j : ℕ) :
    (Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper j =
        ∑d∈Rosser.moduli ss true j,Rosser.modulusSign d*(d:ℝ)⁻¹ := by
  rw [Rosser.sum_moduli ss pr nd]
  have e:=Rosser.evaluate_monomials (fun p=>(p:ℝ)⁻¹) ss true j
  change _ = ((Rosser.monomials ss true j).map (fun xs=>(xs.map (fun p : ℕ=> -(p:ℝ)⁻¹)).prod)).sum at e
  refine e.trans (congrArg List.sum ?_)
  apply List.map_congr_left
  intro xs _
  simpa only [div_eq_mul_inv] using reciprocal_value xs

theorem upper_raw_model {n p j : ℕ} (hp : 0<p) (ss : List Rosser.SieveStep)
    (pr : ∀v∈ss,v.prime.Prime) (nd : (ss.map Rosser.SieveStep.prime).Nodup) :
    raw n p (ss.map Rosser.SieveStep.prime).toFinset ≤
      (n:ℝ)/p*(Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper j +
      ∑d∈Rosser.moduli ss true j,Rosser.modulusSign d*discrepancy n (p*d) := by
  have h := upper_raw (n:=n) (j:=j) hp ss pr nd
  rw [←Rosser.sum_moduli ss pr nd true j (fun d=>(n:ℝ)/(p*d:ℕ)+discrepancy n (p*d))] at h
  apply h.trans_eq
  rw [upper_model ss pr nd,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Expansion over any set of actual marks, with nonnegative weights.
It is valid when the marked prime also occurs in a Rosser modulus. -/
theorem weighted_upper {n j : ℕ} (P : Finset ℕ) (w : ℕ→ℝ)
    (pos : ∀p∈P,0<p) (nonneg : ∀p∈P,0≤w p) (ss : List Rosser.SieveStep)
    (pr : ∀v∈ss,v.prime.Prime) (nd : (ss.map Rosser.SieveStep.prime).Nodup) :
    ∑p∈P,w p*raw n p (ss.map Rosser.SieveStep.prime).toFinset ≤
      ((∑p∈P,w p/(p:ℝ)) * n)*(Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper j +
      rectangle n P (Rosser.moduli ss true j) w Rosser.modulusSign := by
  unfold rectangle
  rw [sum_mul,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h:=mul_le_mul_of_nonneg_left (upper_raw_model (n:=n) (j:=j) (pos p hp) ss pr nd) (nonneg p hp)
  apply h.trans_eq
  rw [mul_add,mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro d _
    ring

/-- Direct substitution of the paper's clipped quarter-bit weights. -/
theorem markRange_upper {n z Y lo hi j : ℕ} (ss : List Rosser.SieveStep)
    (pr : ∀v∈ss,v.prime.Prime) (nd : (ss.map Rosser.SieveStep.prime).Nodup)
    (cut : (ss.map Rosser.SieveStep.prime).toFinset=prefixPrimes z) :
    let P:=prefixPrimes hi \ prefixPrimes lo
    let w:=fun p : ℕ=>max 0 ((Y:ℝ)-DoubleMark.score p)/Y
    markRange n z Y lo hi ≤ ((∑p∈P,w p/(p:ℝ))*n)*
      (Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper j +
      rectangle n P (Rosser.moduli ss true j) w Rosser.modulusSign := by
  dsimp only
  unfold markRange
  rw [←cut]
  apply weighted_upper
  · intro p hp
    exact (mem_prefix.mp (mem_sdiff.mp hp).1).1.pos
  · intro p _
    exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  · exact pr
  · exact nd

end
end LegendreP2.DyadicBlockMachine
