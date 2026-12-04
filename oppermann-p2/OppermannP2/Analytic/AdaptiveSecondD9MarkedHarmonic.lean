import OppermannP2.Analytic.AdaptiveSecondD9Physical
import OppermannP2.Analytic.WeightedFirstMarked

/-! The earlier marked columns retain their bracket and support, with
the linear mark weight evaluated at the new upper score 956. -/

namespace OppermannP2.AdaptiveSecondD9MarkedHarmonic

open Finset
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (boundary Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveWords (profileValue)
open AdaptiveProfileSeeds (profileProduct profileProduct_sound)
open HalfTable (scale halfTableVolume quarterPrefix)
open AdaptivePackedWidePlan (orders)
open AdaptivePackedMarkedHarmonics (archive relative harmonic_at)
open AdaptiveSecondD9Ledger (MarkerBound)

noncomputable section

def weight (p : ℕ) : ℝ := 1 - SievePointwise.score p / 956

def harmonicWord (lo hi roundedError : ℕ) : ℕ :=
  profileProduct (FinePrimeMass.weightedUpper scale lo hi (4*956)) (scale+roundedError)

private theorem reciprocal_word (theta : Theta4) {lo hi : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*956) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight p/(p:ℝ)) ≤
      profileValue (FinePrimeMass.weightedUpper scale lo hi (4*956)) := by
  have mass := FinePrimeMass.rounded_mark_block_score theta
    (Q := scale) (Y := 956) (by decide) ordered span minLog cutoff
  unfold profileValue
  rw [show (2:ℝ)^43 = (scale:ℝ) by norm_num [scale]]
  apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
  simpa only [mul_comm, weight, Nat.cast_ofNat] using mass

/-- The coefficient for a marked bit is its weighted reciprocal word times
one plus the upward-rounded directed relative-error word. -/
theorem harmonic_word (theta : Theta4) {lo hi e : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*956) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight p/(p:ℝ)) * (1+profileValue e) ≤
      profileValue (harmonicWord lo hi e) := by
  have factor : profileValue (scale+e) = 1+profileValue e := by
    unfold profileValue
    rw [Nat.cast_add,add_div]
    norm_num [scale]
  rw [←factor]
  apply le_trans _ (profileProduct_sound _ _)
  exact mul_le_mul_of_nonneg_right (reciprocal_word theta ordered span minLog cutoff)
    (by unfold profileValue; positivity)

/-- A harmonic word and one absolute spatial word give the marked cofactor
price at every half and at any level of its chosen bracket. -/
theorem cofactor_word (theta : Theta4) (n A : ℕ) {lo hi j e spatial : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*956)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true j) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue e)
    (rect : |halfTentRectangle n A (FinePrimeMass.block lo hi) (AdaptiveWindow.moduli (rows true j))
      weight AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    (scale:ℝ) * (∑ p ∈ FinePrimeMass.block lo hi,
      max 0 ((956:ℝ)-SievePointwise.score p) * SieveMass.cofactorMass n A p (boundary 190)) ≤
      ((harmonicWord lo hi e + spatial : ℕ):ℝ)*956*halfTableVolume n 190 := by
  let P := FinePrimeMass.block lo hi
  let W := halfTableVolume n 190
  let m := ∑ p ∈ P, weight p/(p:ℝ)
  let g := ∑ p ∈ P, weight p * SieveMass.cofactorMass n A p (boundary 190)
  have small : 16 < lo := by omega
  have score {p : ℕ} (hp : p ∈ P) : SievePointwise.score p ≤ 956 := by
    have h := FineD9.block_score small ordered.le hp
    have hiR : (hi:ℝ) ≤ 4*956 := by exact_mod_cast cutoff
    linarith only [h,hiR]
  have weightNonneg {p : ℕ} (hp : p ∈ P) : 0 ≤ weight p := by
    unfold weight
    linarith only [score hp]
  have wk : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _)
    (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have bound := AdaptiveWindow.weighted_cofactor_error (z := boundary 190) n A j true P weight
    (fun _ hp => weightNonneg hp) brackets
    (by simpa only [AdaptiveBracket.direction, ite_true, one_mul, HalfTable.quarterPrefix] using relative)
  simp only [AdaptiveBracket.direction, ite_true, one_mul] at bound
  change g - (halfRadius n : ℝ)*m*V (quarterPrefix 190) ≤
    (halfRadius n : ℝ)*m*V (quarterPrefix 190)*profileValue e + _ at bound
  have raw : g ≤ W * (m*(1+profileValue e)) + profileValue spatial * W := by
    have next := bound.trans (add_le_add le_rfl rect)
    unfold W halfTableVolume
    unfold W halfTableVolume at next
    linarith only [next]
  have priced := raw.trans (add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_word theta ordered span minLog cutoff (e := e)) wk) le_rfl)
  let fee (p : ℕ) := max 0 ((956:ℝ)-SievePointwise.score p) *
    SieveMass.cofactorMass n A p (boundary 190)
  have chargeEq (p : ℕ) (hp : p ∈ P) :
      fee p = 956*(weight p * SieveMass.cofactorMass n A p (boundary 190)) := by
    unfold fee
    rw [max_eq_right (sub_nonneg.mpr (score hp)), ←mul_assoc]
    unfold weight
    ring
  change (scale:ℝ) * (∑ p ∈ P, fee p) ≤ _
  calc
    _ = (scale:ℝ)*956*g := by
      rw [mul_assoc]
      apply congrArg (fun x : ℝ => (scale:ℝ)*x)
      unfold g
      rw [mul_sum]
      exact sum_congr rfl chargeEq
    _ ≤ (scale:ℝ)*956*(W*profileValue (harmonicWord lo hi e) + profileValue spatial*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change _ = ((harmonicWord lo hi e + spatial : ℕ):ℝ)*956*W
      rw [Nat.cast_add]
      unfold profileValue
      norm_num [scale]
      ring

def marks (i : ℕ) : Finset ℕ :=
  FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 956 i)

def harmonic (i : ℕ) : ℕ :=
  harmonicWord (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 956 i) (relative i)

set_option Elab.async false in
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem harmonic_total : (∑ i ∈ Ico 47 218, harmonic i) = 8373146379963 := by
  decide +kernel

/-- All the early prime bins use the same clipped endpoint as the first
cell, so their geometry and the selected Rosser brackets carry over. -/
theorem same_marks {i : ℕ} (hi : i ∈ Ico 47 218) : marks i = WeightedMarkedBin.marks i := by
  unfold marks WeightedMarkedBin.marks
  have eq : FineD9.markedBitHi 956 i = FineD9.markedBitHi 955 i := by
    have up := (mem_Ico.mp hi).2
    unfold FineD9.markedBitHi
    rw [min_eq_right (by omega), min_eq_right (by omega)]
  rw [eq]

/-- The only remaining price input is the new spatial word of the same
archived bracket with the score-956 weight. -/
theorem cofactor_of_spatial (theta : Theta4) (root : ThetaRoot) (n A : ℕ) {i spatial : ℕ}
    (hi : i ∈ Ico 47 218)
    (rectangle : |halfTentRectangle n A (marks i)
        (AdaptiveWindow.moduli (AdaptiveReplay.rows orders 190 true (archive i).level))
        weight AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    MarkerBound n A i (harmonic i + spatial) := by
  obtain ⟨lower, upper⟩ := mem_Ico.mp hi
  have old : i ∈ Icc 47 238 := mem_Icc.mpr ⟨lower, by omega⟩
  have width := (harmonic_at old).1
  have ordered : FineD9.markedBitLo 190 i < FineD9.markedBitHi 956 i := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have span : FineD9.markedBitHi 956 i ≤ FineD9.markedBitLo 190 i+16 := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have logLower : 26 ≤ 69*FineD9.markedBitLo 190 i/1600 := by
    unfold FineD9.markedBitLo
    omega
  have cutoff : FineD9.markedBitHi 956 i ≤ 4*956 := min_le_left _ _
  have brackets := AdaptiveReplay.brackets root orders (by decide : 190 ≤ 248)
  rw [show AdaptiveReplay.primePrefix 190 = quarterPrefix 190 from
    AdaptiveReplay.prefix_eq_primesBelow (by decide)] at brackets
  have bound := AdaptivePackedWideError.harmonic_of_lane root true width
  rw [show AdaptiveBracket.direction true = 1 by rfl, one_mul] at bound
  exact cofactor_word theta n A ordered span logLower cutoff brackets bound rectangle

end
end OppermannP2.AdaptiveSecondD9MarkedHarmonic
