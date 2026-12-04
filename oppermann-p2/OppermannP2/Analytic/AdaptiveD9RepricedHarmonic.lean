import OppermannP2.Analytic.WeightedFirstMarked

/-! Harmonic marked prices at selected levels in the existing wide
error lane. -/

namespace OppermannP2.AdaptiveD9RepricedHarmonic

open Finset
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (boundary Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveWords (profileValue)
open AdaptiveProfileSeeds (profileProduct profileProduct_sound)
open HalfTable (scale halfTableVolume quarterPrefix)
open HalfTable.Packed (read)
open AdaptivePackedWidePlan (orders)
open private WeightedFirstMarked.bracket from OppermannP2.Analytic.WeightedFirstMarked

noncomputable section

set_option Elab.async false

def weight (Y p : ℕ) : ℝ := 1 - SievePointwise.score p / Y

def harmonicWord (Y lo hi roundedError : ℕ) : ℕ :=
  profileProduct (FinePrimeMass.weightedUpper scale lo hi (4*Y)) (scale+roundedError)

private theorem reciprocal_word (theta : Theta4) {Y lo hi : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*Y) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) ≤
      profileValue (FinePrimeMass.weightedUpper scale lo hi (4*Y)) := by
  have mass := FinePrimeMass.rounded_mark_block_score theta
    (Q := scale) (Y := Y) (by decide) ordered span minLog cutoff
  unfold profileValue
  rw [show (2:ℝ)^43 = (scale:ℝ) by norm_num [scale]]
  apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
  simpa only [mul_comm, weight] using mass

/-- The coefficient for a marked bit is its weighted reciprocal word times
one plus the upward-rounded directed relative-error word. -/
theorem harmonic_word (theta : Theta4) {Y lo hi e : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*Y) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight Y p/(p:ℝ)) * (1+profileValue e) ≤
      profileValue (harmonicWord Y lo hi e) := by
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
theorem cofactor_word (theta : Theta4) (n A : ℕ) {Y lo hi j e spatial : ℕ}
    (ypos : 0 < Y) (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*Y)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true j) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue e)
    (rect : |halfTentRectangle n A (FinePrimeMass.block lo hi) (AdaptiveWindow.moduli (rows true j))
      (weight Y) AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    (scale:ℝ) * (∑ p ∈ FinePrimeMass.block lo hi,
      max 0 ((Y:ℝ)-SievePointwise.score p) * SieveMass.cofactorMass n A p (boundary 190)) ≤
      ((harmonicWord Y lo hi e + spatial : ℕ):ℝ)*Y*halfTableVolume n 190 := by
  have yr : (0:ℝ) < Y := Nat.cast_pos.mpr ypos
  let P := FinePrimeMass.block lo hi
  let W := halfTableVolume n 190
  let m := ∑ p ∈ P, weight Y p/(p:ℝ)
  let g := ∑ p ∈ P, weight Y p * SieveMass.cofactorMass n A p (boundary 190)
  have small : 16 < lo := by omega
  have score {p : ℕ} (hp : p ∈ P) : SievePointwise.score p ≤ Y := by
    have h := FineD9.block_score small ordered.le hp
    have hiR : (hi:ℝ) ≤ 4*Y := by exact_mod_cast cutoff
    linarith only [h,hiR]
  have weightNonneg {p : ℕ} (hp : p ∈ P) : 0 ≤ weight Y p := by
    unfold weight
    exact sub_nonneg.mpr ((div_le_one yr).mpr (score hp))
  have wk : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _)
    (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have bound := AdaptiveWindow.weighted_cofactor_error (z := boundary 190) n A j true P (weight Y)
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
  let fee (p : ℕ) := max 0 ((Y:ℝ)-SievePointwise.score p) *
    SieveMass.cofactorMass n A p (boundary 190)
  have chargeEq (p : ℕ) (hp : p ∈ P) :
      fee p = Y*(weight Y p * SieveMass.cofactorMass n A p (boundary 190)) := by
    unfold fee
    rw [max_eq_right (sub_nonneg.mpr (score hp)), ←mul_assoc]
    unfold weight
    field_simp [yr.ne']
  change (scale:ℝ) * (∑ p ∈ P, fee p) ≤ _
  calc
    _ = (scale:ℝ)*Y*g := by
      rw [mul_assoc]
      apply congrArg (fun x : ℝ => (scale:ℝ)*x)
      unfold g
      rw [mul_sum]
      exact sum_congr rfl chargeEq
    _ ≤ (scale:ℝ)*Y*(W*profileValue (harmonicWord Y lo hi e) + profileValue spatial*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change _ = ((harmonicWord Y lo hi e + spatial : ℕ):ℝ)*Y*W
      rw [Nat.cast_add]
      unfold profileValue
      norm_num [scale]
      ring

def MarkerBound (Y n A i word : ℕ) : Prop :=
  (scale:ℝ) * ∑ p ∈ FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi Y i),
    max 0 ((Y:ℝ)-SievePointwise.score p)*SieveMass.cofactorMass n A p (boundary 190) ≤
    (word:ℝ)*Y*halfTableVolume n 190

def marks (Y i : ℕ) : Finset ℕ :=
  FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi Y i)

noncomputable def harmonic (Y i j : ℕ) : ℕ :=
  harmonicWord Y (FineD9.markedBitLo 190 i) (FineD9.markedBitHi Y i)
    (read AdaptivePackedWideError.row190 true j ⌈/⌉ 32)

theorem same_marks_at {Y i : ℕ} (hy : 872 ≤ Y) (hi : i ∈ Ico 47 218) :
    marks Y i = WeightedMarkedBin.marks i := by
  unfold marks WeightedMarkedBin.marks
  have eq : FineD9.markedBitHi Y i = FineD9.markedBitHi 955 i := by
    have up := (mem_Ico.mp hi).2
    unfold FineD9.markedBitHi
    rw [min_eq_right (by omega), min_eq_right (by omega)]
  rw [eq]

theorem same_marks {Y i : ℕ} (hy : 955 ≤ Y) (hi : i ∈ Ico 47 218) :
    marks Y i = WeightedMarkedBin.marks i :=
  same_marks_at (by omega) hi

/-- Reuse the checked wide bracket at any certified level, with the
chosen upper score in the marked weight. -/
theorem cofactor_of_spatial (theta : Theta4) (root : ThetaRoot) (n A : ℕ)
    {Y i j spatial : ℕ} (hy : 955 ≤ Y) (hi : i ∈ Ico 47 218) (fit : j < 833)
    (rectangle : |halfTentRectangle n A (marks Y i)
        (AdaptiveWindow.moduli (AdaptiveReplay.rows orders 190 true j))
        (weight Y) AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    MarkerBound Y n A i (harmonic Y i j + spatial) := by
  obtain ⟨lower, upper⟩ := mem_Ico.mp hi
  have ordered : FineD9.markedBitLo 190 i < FineD9.markedBitHi Y i := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have span : FineD9.markedBitHi Y i ≤ FineD9.markedBitLo 190 i+16 := by
    unfold FineD9.markedBitLo FineD9.markedBitHi
    omega
  have logLower : 26 ≤ 69*FineD9.markedBitLo 190 i/1600 := by
    unfold FineD9.markedBitLo
    omega
  have cutoff : FineD9.markedBitHi Y i ≤ 4*Y := min_le_left _ _
  have brackets := WeightedFirstMarked.bracket root
  have bound := AdaptivePackedWideError.harmonic_of_lane root true fit
  rw [show AdaptiveBracket.direction true = 1 by rfl, one_mul] at bound
  exact cofactor_word theta n A (by omega) ordered span logLower cutoff brackets bound rectangle

end
end OppermannP2.AdaptiveD9RepricedHarmonic
