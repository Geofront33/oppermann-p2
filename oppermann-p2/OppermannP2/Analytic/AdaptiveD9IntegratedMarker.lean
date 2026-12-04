import OppermannP2.Analytic.AdaptiveD9IntegratedMarkMass
import OppermannP2.Analytic.AdaptiveD9VariableMarked

/-! The integrated weighted reciprocal estimate gives a marked-column
bound on the same adaptive rows, with no finite ψ estimate. -/

namespace OppermannP2.AdaptiveD9IntegratedMarker

open Finset Real LegendreP2
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (boundary)
open AdaptiveD9RepricedHarmonic (weight)
open AdaptiveD9VariableMarkGeometry (marks bit_bounds)
open AdaptiveD9VariableMarked (MarkerBound)
open AdaptiveWords (profileValue)
open AdaptiveProfileSeeds (profileProduct profileProduct_sound)
open FineD9 (markedBitLo markedBitHi)
open HalfTable (scale halfTableVolume quarterPrefix)

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192

def harmonic (Z Y i e : ℕ) : ℕ := profileProduct
  (AdaptiveD9IntegratedMarkMass.word scale (markedBitLo Z i) (markedBitHi Y i) (4*Y)) (scale+e)

theorem harmonic_sound {Z Y i e : ℕ} (zlo : 190 ≤ Z) (zy : Z < Y)
    (hi : i ∈ Icc (Z/4) ((Y-1)/4)) :
    (∑ p ∈ marks Z Y i,weight Y p/(p:ℝ))*(1+profileValue e) ≤ profileValue (harmonic Z Y i e) := by
  obtain ⟨_,lower,order,span,cut⟩ := bit_bounds zlo zy hi
  have yPos : 0 < (Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have twoLog : 0 < log 2 := log_pos (by norm_num)
  have matchScore (p : ℕ) : SievePointwise.score p / Y = log p / log (FinePrimeMass.boundary (4*Y)) := by
    rw [SievePointwise.score,logb,FinePrimeMass.boundary_log]
    push_cast
    field_simp
    ring
  let word := AdaptiveD9IntegratedMarkMass.word scale (markedBitLo Z i) (markedBitHi Y i) (4*Y)
  have mass : (∑ p ∈ marks Z Y i,weight Y p/(p:ℝ)) ≤ profileValue word := by
    unfold profileValue
    rw [show (2:ℝ)^43 = (scale:ℝ) by norm_num [scale]]
    apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).mpr
    simpa only [mul_comm,weight,matchScore,marks,word] using
      AdaptiveD9IntegratedMarkMass.word_sound scale lower order span cut
  have relative : profileValue (scale+e) = 1+profileValue e := by
    unfold profileValue
    rw [Nat.cast_add,add_div]
    norm_num [scale]
  rw [←relative]
  apply le_trans _ (profileProduct_sound word (scale+e))
  exact mul_le_mul_of_nonneg_right mass (by unfold profileValue; positivity)

theorem cofactor {n A Z Y i j e s : ℕ}
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4))
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (relative : AdaptiveSupport.harmonic (rows true j)-V (quarterPrefix Z) ≤ V (quarterPrefix Z)*profileValue e)
    (rect : |halfTentRectangle n A (marks Z Y i) (AdaptiveWindow.moduli (rows true j)) (weight Y) AdaptiveWindow.sign|
      ≤ profileValue s * halfTableVolume n Z) :
    MarkerBound Z Y n A i (harmonic Z Y i e+s) := by
  obtain ⟨_,lower,order,_,cut⟩ := bit_bounds zlo zy hi
  have yr : (0:ℝ) < Y := Nat.cast_pos.mpr (by omega)
  let P := marks Z Y i
  let W := halfTableVolume n Z
  let m := ∑ p ∈ P, weight Y p/(p:ℝ)
  let g := ∑ p ∈ P, weight Y p * SieveMass.cofactorMass n A p (boundary Z)
  have score {p : ℕ} (hp : p ∈ P) : SievePointwise.score p ≤ Y := by
    have h := FineD9.block_score (by omega : 16 < markedBitLo Z i) order.le hp
    have top : (markedBitHi Y i:ℝ) ≤ 4*Y := by exact_mod_cast cut
    linarith only [h,top]
  have nonneg {p : ℕ} (hp : p ∈ P) : 0 ≤ weight Y p := by
    unfold weight
    exact sub_nonneg.mpr ((div_le_one yr).mpr (score hp))
  have vol : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _)
    (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have bound := AdaptiveWindow.weighted_cofactor_error (z := boundary Z) n A j true P (weight Y)
    (fun _ hp => nonneg hp) brackets
    (by simpa only [AdaptiveBracket.direction,ite_true,one_mul,quarterPrefix] using relative)
  simp only [AdaptiveBracket.direction,ite_true,one_mul] at bound
  change g - (halfRadius n:ℝ)*m*V (quarterPrefix Z) ≤
    (halfRadius n:ℝ)*m*V (quarterPrefix Z)*profileValue e + _ at bound
  have raw : g ≤ W*(m*(1+profileValue e))+profileValue s*W := by
    have next := bound.trans (add_le_add le_rfl rect)
    unfold W halfTableVolume
    unfold W halfTableVolume at next
    linarith only [next]
  have priced := raw.trans (add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_sound zlo zy hi (e:=e)) vol) le_rfl)
  let fee (p : ℕ) := max 0 ((Y:ℝ)-SievePointwise.score p)*SieveMass.cofactorMass n A p (boundary Z)
  have charge (p : ℕ) (hp : p ∈ P) : fee p = Y*(weight Y p*SieveMass.cofactorMass n A p (boundary Z)) := by
    unfold fee
    rw [max_eq_right (sub_nonneg.mpr (score hp)),←mul_assoc]
    unfold weight
    field_simp [yr.ne']
  change (scale:ℝ)*(∑ p ∈ P,fee p) ≤ _
  calc
    _ = (scale:ℝ)*Y*g := by
      rw [mul_assoc]
      apply congrArg (fun x : ℝ => (scale:ℝ)*x)
      unfold g
      rw [mul_sum]
      exact sum_congr rfl charge
    _ ≤ (scale:ℝ)*Y*(W*profileValue (harmonic Z Y i e)+profileValue s*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change _ = ((harmonic Z Y i e+s:ℕ):ℝ)*Y*W
      rw [Nat.cast_add]
      unfold profileValue
      norm_num [scale]
      ring


#print axioms harmonic_sound
#print axioms cofactor

end
end OppermannP2.AdaptiveD9IntegratedMarker
