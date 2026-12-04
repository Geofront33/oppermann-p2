import OppermannP2.Analytic.AdaptiveD9BandColumnModel

/-! At an endpoint the rounded marked prices bound the unrounded convex
model from above, provided the selected D5 term is active or has zero
density. This lets endpoint checks use integer arithmetic. -/

namespace OppermannP2.BrunBudget

open Finset Real
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open WeightedMarkedRectangle (primeWord modulusWord)
open WeightedMarkedCell (Method)
open AdaptiveD9RepricedCells (withPower)
open AdaptiveD9VariableMarked (normWord)

set_option Elab.async false
set_option maxHeartbeats 0

theorem markedCell_lower (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (anchor height i r density : ℕ) (shape : Method)
    (direct : ∀ l q, shape=.direct l q → density=0 ∨
      (-224 ≤ WeightedMarkedD5.exponentNumerator (anchor+height) i r ∧
        WeightedMarkedD5.exponentNumerator (anchor+height) i r ≤ -56)) :
    markedCellModel power anchor i r density height shape ≤
      ((withPower power (anchor+height) i r shape).word i r density:ℝ) := by
  cases shape with
  | early => simp [withPower,Method.word,markedCellModel]
  | direct first second =>
    let m := WeightedMarkedD5.exponentNumerator (anchor+height) i r
    have shift : WeightedMarkedD5.exponentNumerator anchor i r*8-(8*height:ℕ)=m*8 := by
      simp only [m,WeightedMarkedD5.exponentNumerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      omega
    rcases direct first second rfl with empty | ⟨lo,hi⟩
    · rw [empty]
      have zero (w : ℕ) : productWord w 0=0 := by unfold productWord ceilDiv; simp [unit]
      simp only [markedCellModel,zero,Nat.cast_zero,zero_div,mul_zero]
      exact Nat.cast_nonneg _
    · have lin := tight (m*4)
      have quad := tight (m*8)
      have a : ((m*4:ℤ):ℝ)/32=(m:ℝ)/8 := by push_cast; ring
      have b : ((m*8:ℤ):ℝ)/32=(m:ℝ)/4 := by push_cast; ring
      rw [a] at lin
      rw [b] at quad
      have price := (weightedD5_envelope i density lo hi lin quad).below
      simpa only [withPower,Method.word,markedCellModel,powerAt_shift,shift,b,Nat.cast_ofNat,m] using price
  | completeModulus _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight r i r anchor height
    exact (weightedD6_envelope d p n density (primeWord i) (modulusWord r density)).below
  | completePrime _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight i r i anchor height
    exact (weightedD6_envelope d p n (primeWord i) (modulusWord r density) (primeWord i)).below
  | truncateModulus j _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight r i j anchor height
    exact (weightedD7_envelope d p n ordinaryPositiveWord ordinaryNegativeWord (modulusWord r density) (primeWord i)).below
  | truncatePrime j lag _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight i r j anchor height
    exact (weightedD7_envelope d p n (primePositiveWord j) (primeNegativeWord j lag) (primeWord i) (modulusWord r density)).below

theorem spatialSum_lower (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (Z anchor i h : ℕ) (col : Column)
    (direct : ∀ r ∈ range col.modulusEnd, ∀ l q, (cell col r).method=.direct l q →
      (cell col r).density=0 ∨ (-224 ≤ WeightedMarkedD5.exponentNumerator (anchor+h) i r ∧
        WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -56)) :
    spatialSumModel power Z anchor i col h ≤ spatialSum power Z (anchor+h) i col := by
  simp only [spatialSum,spatialSumModel,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro r hr
  have term := markedCell_lower power tight anchor h i r (cell col r).density (cell col r).method (direct r hr)
  let w := (withPower power (anchor+h) i r (cell col r).method).word i r (cell col r).density
  have bill := (ceilDiv_envelope (normWord Z*w) unit (by decide)).below
  have scale : 0 ≤ (normWord Z:ℝ)/unit := by positivity
  have round : ((normWord Z:ℝ)/unit)*(w:ℝ) ≤ (productWord (normWord Z) w:ℝ) := by
    simpa only [Nat.cast_mul,div_mul_eq_mul_div,productWord] using bill
  exact (mul_le_mul_of_nonneg_left term scale).trans round

theorem column_lower (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    {Z : ℕ} (bank : AdaptiveD9CompactMarkerBank.AtCutoff.Bank Z)
    (anchor h Y i : ℕ) (col : Column) (yp : 0 < Y) (cut : Z ≤ Y) (inside : 4*(i+1) ≤ Y)
    (direct : ∀ r ∈ range col.modulusEnd, ∀ l q, (cell col r).method=.direct l q →
      (cell col r).density=0 ∨ (-224 ≤ WeightedMarkedD5.exponentNumerator (anchor+h) i r ∧
        WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -56)) :
    columnModel power Z anchor i (AdaptiveD9CompactMarkerBank.AtCutoff.relativeWord bank col.level) col Y h ≤
      (Y:ℝ)*AdaptiveD9CompactMarkerBank.AtCutoff.bandMarkWordWith bank power (anchor+h) Y i col := by
  let e := AdaptiveD9CompactMarkerBank.AtCutoff.relativeWord bank col.level
  let w := spatialSum power Z (anchor+h) i col
  let U := max Z (4*i)
  have lower : U ≤ Y := by unfold U; omega
  have model := spatialSum_lower power tight Z anchor i h col direct
  have refl : WordEnvelope w (w:ℝ) 0 := ⟨Nat.cast_nonneg _,le_rfl,by simp⟩
  have cap := (refl.clear_cap (Y:=Y) (u:=U) yp).below
  have harm := (harmonic_envelope (Z:=Z) (Y:=Y) (i:=i) (e:=e) yp inside).below
  have scaled := mul_le_mul_of_nonneg_left model (Nat.cast_nonneg (α:=ℝ) (Y-U))
  simp only [Nat.cast_mul,Nat.cast_sub lower] at cap harm scaled
  unfold columnModel
  change _ ≤ (Y:ℝ)*(AdaptiveD9IntegratedMarker.harmonic Z Y i e+
    productWord (fractionWord (Y-U) Y) w:ℕ)
  rw [Nat.cast_add,mul_add]
  exact add_le_add harm (scaled.trans cap)

#print axioms markedCell_lower
#print axioms spatialSum_lower
#print axioms column_lower

end OppermannP2.BrunBudget
