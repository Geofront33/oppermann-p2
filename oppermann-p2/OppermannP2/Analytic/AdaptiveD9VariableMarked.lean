import OppermannP2.Analytic.AdaptiveD9VariableMarkGeometry

/-! Assemble the variable-cutoff marked column with the directed harmonic
relative error and weighted prime-mass bounds. -/

namespace OppermannP2.AdaptiveD9VariableMarked

open Finset Real LegendreP2 BrunBudget
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9RepricedHarmonic (weight)
open AdaptiveD9VariableMarkGeometry (marks cap capWord markWeight bit_bounds cap_pos cap_le)
open AdaptiveWords (profileValue)
open FineD9 (markedBitLo markedBitHi)
open HalfTable (scale halfTableVolume quarterPrefix)
open AdaptiveSecondRectangle (modulusBin)
open private root_bill rootWord from OppermannP2.Analytic.AdaptiveD9LocalColumns
open private sharp_bill sharpWord from OppermannP2.Analytic.AdaptiveD9SharpColumns

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192

def normWord (Z : ℕ) : ℕ := fractionWord (309*Z) 500

def spatialWord (Z Y i q : ℕ) (words : ℕ → ℕ) : ℕ :=
  productWord (capWord Z Y i) (∑ r ∈ range q, productWord (normWord Z) (words r))

theorem spatial (theta : Theta4) {n A Z Y i j q : ℕ} (hn : 40001 ≤ n)
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) (level : j ≤ 4*q) (hq : 2 ≤ q)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (words : ℕ → ℕ) (bounds : ∀ r < q,
      |halfTentRectangle n A (modulusBin rows j r) (marks Z Y i) AdaptiveWindow.sign (markWeight Z Y i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ value (words r)) :
    |halfTentRectangle n A (marks Z Y i) (AdaptiveWindow.moduli (rows true j)) (weight Y) AdaptiveWindow.sign| ≤
      profileValue (spatialWord Z Y i q words)*halfTableVolume n Z := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let W := halfTableVolume n Z
  let D := AdaptiveWindow.moduli (rows true j)
  let P := marks Z Y i
  let R (r : ℕ) := halfTentRectangle n A (modulusBin rows j r) P AdaptiveWindow.sign (markWeight Z Y i)
  have hnPos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have sp : 0 < S := by dsimp [S]; positivity
  have vol : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have rn : (309:ℝ)/500*Z ≤ value (normWord Z) := by
    unfold normWord
    rw [show (309:ℝ)/500*Z = ((309*Z:ℕ):ℝ)/500 by push_cast; ring]
    exact fractionWord_sound (309*Z) 500 (by decide)
  have normalize : S ≤ value (normWord Z) * W :=
    (AdaptiveD9SharpSpatial.normalization theta hn (Z:=Z) (by omega)).trans
      (mul_le_mul_of_nonneg_right rn vol)
  have norm_cells (r : ℕ) (hr : r ∈ range q) :
      |R r| ≤ value (productWord (normWord Z) (words r))*W := by
    have bound := (div_le_iff₀ sp).mp (bounds r (mem_range.mp hr))
    have pos : 0 ≤ value (words r) := by unfold value; positivity
    calc
      _ ≤ value (words r)*S := bound
      _ ≤ value (words r)*(value (normWord Z)*W) := mul_le_mul_of_nonneg_left normalize pos
      _ = (value (normWord Z)*value (words r))*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (productWord_sound _ _) vol
  have sum_bound : |∑ r ∈ range q, R r| ≤
      value (∑ r ∈ range q, productWord (normWord Z) (words r))*W := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [←sum_mul,value,Nat.cast_sum,sum_div] using sum_le_sum norm_cells
  have partition : (∑ r ∈ range q, R r) =
      halfTentRectangle n A D P AdaptiveWindow.sign (markWeight Z Y i) :=
    BrunLedger.modulus_partition n A D P (range q) AdaptiveWindow.sign (markWeight Z Y i)
      (fun d hd => mem_range.mpr ((Nat.log2_lt (AdaptivePairAxis.smooth_moduli brackets true j hd).1.ne').mpr
        (AdaptivePairDensity.dlt brackets true level hq hd)))
  have convert : halfTentRectangle n A P D (weight Y) AdaptiveWindow.sign =
      cap Z Y i * halfTentRectangle n A D P AdaptiveWindow.sign (markWeight Z Y i) := by
    unfold halfTentRectangle
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_comm p d]
    unfold markWeight
    field_simp [(cap_pos zy hi).ne']
  have pv : profileValue (spatialWord Z Y i q words) = value (spatialWord Z Y i q words) := by
    simp only [profileValue,value,BrunBudget.unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [pv,convert,abs_mul,abs_of_pos (cap_pos zy hi),← partition]
  calc
    _ ≤ cap Z Y i * (value (∑ r ∈ range q, productWord (normWord Z) (words r))*W) :=
      mul_le_mul_of_nonneg_left sum_bound (cap_pos zy hi).le
    _ ≤ value (capWord Z Y i) * (value (∑ r ∈ range q, productWord (normWord Z) (words r))*W) :=
      mul_le_mul_of_nonneg_right (cap_le (i:=i) zy) (mul_nonneg (by unfold value; positivity) vol)
    _ = (value (capWord Z Y i) * value (∑ r ∈ range q, productWord (normWord Z) (words r)))*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (productWord_sound _ _) vol

abbrev MarkerBound (Z Y n A i word : ℕ) :=
  (scale:ℝ)*∑ p ∈ marks Z Y i,
    max 0 ((Y:ℝ)-SievePointwise.score p)*SieveMass.cofactorMass n A p (boundary Z) ≤
      (word:ℝ)*Y*halfTableVolume n Z

def harmonicWord (Z Y i e : ℕ) : ℕ :=
  if 63 ≤ i then sharpWord Y (markedBitLo Z i) (markedBitHi Y i) e
  else rootWord Y (markedBitLo Z i) (markedBitHi Y i) e

private theorem harmonic_mass (root : ThetaRoot) (strong : StrongTheta) {Z Y i e : ℕ}
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4)) :
    (∑ p ∈ marks Z Y i,weight Y p/(p:ℝ))*(1+profileValue e) ≤ profileValue (harmonicWord Z Y i e) := by
  obtain ⟨_,lower,order,span,cut⟩ := bit_bounds zlo zy hi
  have logLower : 26 ≤ 69*markedBitLo Z i/1600 := by omega
  by_cases later : 63 ≤ i
  · rw [harmonicWord,ite_eq_left later]
    exact sharp_bill strong (by unfold markedBitLo; omega) order span logLower cut
  · rw [harmonicWord,ite_eq_right later]
    exact root_bill root lower (by unfold markedBitHi; omega) order span logLower cut

theorem cofactor (root : ThetaRoot) (strong : StrongTheta) {n A Z Y i j e s : ℕ}
    (zlo : 190 ≤ Z) (zy : Z < Y) (hi : i ∈ Icc (Z/4) ((Y-1)/4))
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix Z) rows)
    (relative : AdaptiveSupport.harmonic (rows true j)-V (quarterPrefix Z) ≤ V (quarterPrefix Z)*profileValue e)
    (rect : |halfTentRectangle n A (marks Z Y i) (AdaptiveWindow.moduli (rows true j)) (weight Y) AdaptiveWindow.sign|
      ≤ profileValue s * halfTableVolume n Z) :
    MarkerBound Z Y n A i (harmonicWord Z Y i e+s) := by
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
    (mul_le_mul_of_nonneg_left (harmonic_mass root strong zlo zy hi (e:=e)) vol) le_rfl)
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
    _ ≤ (scale:ℝ)*Y*(W*profileValue (harmonicWord Z Y i e)+profileValue s*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change _ = ((harmonicWord Z Y i e+s:ℕ):ℝ)*Y*W
      rw [Nat.cast_add]
      unfold profileValue
      norm_num [scale]
      ring

#print axioms spatial
#print axioms cofactor

end
end OppermannP2.AdaptiveD9VariableMarked
