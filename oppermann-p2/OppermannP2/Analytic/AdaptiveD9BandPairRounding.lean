import OppermannP2.Analytic.AdaptiveD9BandRounding
import OppermannP2.Analytic.AdaptivePairD6Words

/-! The pair prices use the archived 128-cell grid. Its finite bracket
width controls outward rounding after the negative exponent shift. -/

namespace OppermannP2.BrunBudget

open Real LegendreP2

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

private theorem residues : ∀ i : Fin 128, (Grid.cell i.val).2 ≤ (Grid.cell i.val).1+671 := by decide +kernel

private theorem splitGridEdge (z : ℤ) :
    Cutpoints.edge (z:ℝ) = (2:ℝ)^(z/128) * Cutpoints.edge (((z%128).toNat:ℕ):ℝ) := by
  have hr : 0 ≤ z%128 := Int.emod_nonneg _ (by decide)
  have hz := Int.emod_add_mul_ediv z 128
  have expEq : (z:ℝ)/128 = ((z/128:ℤ):ℝ)+((z%128).toNat:ℝ)/128 := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hr]
    have hh : ((z%128:ℤ):ℝ)+128*((z/128:ℤ):ℝ)=z := by exact_mod_cast hz
    linarith
  unfold Cutpoints.edge
  rw [expEq,rpow_add (by norm_num),rpow_intCast]

/-- For the pair exponent range used by the shared bands, all log-grid and
integer division errors together cost at most two words. -/
theorem pairGrid_envelope {z : ℤ} (cap : z ≤ -1280) :
    WordEnvelope (Grid.upper z) ((unit:ℝ)*Cutpoints.edge (z:ℝ)) 2 := by
  let k := z/128
  let j := (z%128).toNat
  let d := (-k).toNat
  have jfit : j < 128 := by unfold j; omega
  have kneg : ¬0 ≤ k := by unfold k; omega
  have dp : 10 ≤ d := by unfold d k; omega
  have bracket := Grid.cell_bounds jfit
  have tail : ((Grid.cell j).2:ℝ) ≤ (Grid.cell j).1+671 := by
    exact_mod_cast residues ⟨j,jfit⟩
  have hiCell : ((Grid.cell j).2:ℝ) ≤ (unit:ℝ)*Cutpoints.edge (j:ℝ)+671 := by
    exact tail.trans (add_le_add_left bracket.1 _)
  have lo : (unit:ℝ)*Cutpoints.edge (z:ℝ) ≤ Grid.upper z := Grid.upper_bound z
  have nonnegative : 0 ≤ (unit:ℝ)*Cutpoints.edge (z:ℝ) := by unfold Cutpoints.edge; positivity
  have split : (unit:ℝ)*Cutpoints.edge (z:ℝ)=((unit:ℝ)*Cutpoints.edge (j:ℝ))/(2:ℝ)^d := by
    rw [splitGridEdge]
    have neg : k=-(d:ℤ) := by unfold d; omega
    change (unit:ℝ)*((2:ℝ)^k*Cutpoints.edge (j:ℝ))=_
    rw [neg,zpow_neg,zpow_natCast,div_eq_mul_inv]
    ring
  refine ⟨nonnegative,lo,?_⟩
  change ((if 0≤k then (Grid.cell j).2*2^k.toNat
    else if 44≤d then 1 else Elementary.up (Grid.cell j).2 (2^d):ℕ):ℝ) ≤ _
  rw [ite_eq_right kneg]
  by_cases large : 44 ≤ d
  · rw [ite_eq_left large,Nat.cast_one]
    linarith only [nonnegative]
  · rw [ite_eq_right large,split]
    have ceil := (ceilDiv_envelope (Grid.cell j).2 (2^d) (Nat.two_pow_pos _)).above
    have den : (0:ℝ) ≤ (2:ℝ)^d := by positivity
    have divided := div_le_div_of_nonneg_right hiCell den
    have power : 671 ≤ (2:ℝ)^d := by
      have h : 671 ≤ (2:ℕ)^d := (by decide : 671 ≤ (2:ℕ)^10).trans (Nat.pow_le_pow_right (by decide) dp)
      exact_mod_cast h
    have resid : 671/(2:ℝ)^d ≤ 1 := (div_le_one (by positivity)).mpr power
    rw [add_div] at divided
    push_cast at ceil
    change (ceilDiv (Grid.cell j).2 (2^d):ℝ) ≤ _
    linarith only [ceil,divided,resid]

#print axioms pairGrid_envelope

end OppermannP2.BrunBudget
