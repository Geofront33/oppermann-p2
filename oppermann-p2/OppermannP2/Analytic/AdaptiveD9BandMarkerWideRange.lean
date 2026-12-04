import OppermannP2.Analytic.AdaptiveD9BandMarkerLower

/-! The unrounded D5 quadratic is bounded by both rounded D5 branches.
The lower endpoint model therefore needs no lower exponent cutoff. -/

namespace OppermannP2.BrunBudget

open Finset Real
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open WeightedMarkedCell (Method)
open AdaptiveD9RepricedCells (withPower)
open AdaptiveD9VariableMarked (normWord)

set_option Elab.async false
set_option maxHeartbeats 0

private theorem direct_model_le_linear {m : ℤ} (last : m ≤ -8) :
    ((unit:ℝ)*binaryPower ((m:ℝ)/4))*(152/99) ≤ (unit:ℝ)*binaryPower ((m:ℝ)/8) := by
  let x := binaryPower ((m:ℝ)/8)
  have square : binaryPower ((m:ℝ)/4)=x*x := by
    unfold x binaryPower
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have small : x≤(2:ℝ)^(-1:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    have h : (m:ℝ) ≤ -8 := by exact_mod_cast last
    linarith
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_one] at small
  have scale : x*(152/99)≤1 := by norm_num at small ⊢; linarith only [small]
  rw [square,show binaryPower ((m:ℝ)/8)=x by rfl]
  have nonnegative : 0≤(unit:ℝ)*x := by unfold x binaryPower; positivity
  convert (mul_le_mul_of_nonneg_left scale nonnegative) using 1 <;> ring

/-- The lower endpoint model for a rectangle uses the same formula after
the D5 quadratic power has reached the bottom of the integer grid. -/
theorem markedCell_lower_wide (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (anchor height i r density : ℕ) (shape : Method)
    (direct : ∀ l q, shape=.direct l q → density=0 ∨
      WeightedMarkedD5.exponentNumerator (anchor+height) i r ≤ -8) :
    markedCellModel power anchor i r density height shape ≤
      ((withPower power (anchor+height) i r shape).word i r density:ℝ) := by
  cases shape with
  | direct first second =>
    let m := WeightedMarkedD5.exponentNumerator (anchor+height) i r
    have shift : WeightedMarkedD5.exponentNumerator anchor i r*8-(8*height:ℕ)=m*8 := by
      simp only [m,WeightedMarkedD5.exponentNumerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      omega
    rcases direct first second rfl with empty | hi
    · apply markedCell_lower power tight anchor height i r density (.direct first second)
      intro _ _ _
      exact Or.inl empty
    · have lin := tight (m*4)
      have quad := tight (m*8)
      have a : ((m*4:ℤ):ℝ)/32=(m:ℝ)/8 := by push_cast; ring
      have b : ((m*8:ℤ):ℝ)/32=(m:ℝ)/4 := by push_cast; ring
      rw [a] at lin
      rw [b] at quad
      let c := productWord (WeightedMarkedRectangle.primeWord i) density
      have coef : 0≤(c:ℝ)/unit := by positivity
      have linear := (lin.constant_product c).below
      have quadratic := ((quad.scaled 152 99 (by decide)).constant_product c).below
      simp only [withPower,Method.word,WeightedMarkedD5.word,markedCellModel,powerAt_shift,shift,b,m]
      change ((unit:ℝ)*binaryPower ((m:ℝ)/4))*(152/99)*((c:ℝ)/unit) ≤
        (productWord c (min (power (m*4)) (scaleWord (power (m*8)) 152 99)):ℝ)
      by_cases chosen : power (m*4) ≤ scaleWord (power (m*8)) 152 99
      · rw [min_eq_left chosen]
        exact (mul_le_mul_of_nonneg_right (direct_model_le_linear hi) coef).trans linear
      · rw [min_eq_right (le_of_not_ge chosen)]
        simpa only [Nat.cast_ofNat,one_mul] using quadratic
  | _ =>
    apply markedCell_lower power tight anchor height i r density
    intro _ _ different
    cases different

theorem column_lower_wide_with_relative (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (Z e : ℕ)
    (anchor h Y i : ℕ) (col : Column) (yp : 0<Y) (cut : Z≤Y) (inside : 4*(i+1)≤Y)
    (direct : ∀ r∈range col.modulusEnd, ∀ l q, (cell col r).method=.direct l q →
      (cell col r).density=0 ∨ WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -8) :
    columnModel power Z anchor i e col Y h ≤
      (Y:ℝ)*AdaptiveD9RepricedCells.bandWordWithRelative power Z e (anchor+h) Y i col := by
  let w := spatialSum power Z (anchor+h) i col
  let U := max Z (4*i)
  have lower : U≤Y := by unfold U; omega
  have model : spatialSumModel power Z anchor i col h≤w := by
    simp only [w,spatialSum,spatialSumModel,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro r hr
    have term := markedCell_lower_wide power tight anchor h i r (cell col r).density (cell col r).method (direct r hr)
    let word := (withPower power (anchor+h) i r (cell col r).method).word i r (cell col r).density
    have bill := (ceilDiv_envelope (normWord Z*word) unit (by decide)).below
    have scale : 0≤(normWord Z:ℝ)/unit := by positivity
    have round : ((normWord Z:ℝ)/unit)*(word:ℝ)≤(productWord (normWord Z) word:ℝ) := by
      simpa only [Nat.cast_mul,div_mul_eq_mul_div,productWord] using bill
    exact (mul_le_mul_of_nonneg_left term scale).trans round
  have exactWord : WordEnvelope w (w:ℝ) 0 := ⟨Nat.cast_nonneg _,le_rfl,by simp⟩
  have cap := (exactWord.clear_cap (Y:=Y) (u:=U) yp).below
  have term := (harmonic_envelope (Z:=Z) (Y:=Y) (i:=i) (e:=e) yp inside).below
  have scaled := mul_le_mul_of_nonneg_left model (Nat.cast_nonneg (α:=ℝ) (Y-U))
  simp only [Nat.cast_mul,Nat.cast_sub lower] at cap term scaled
  unfold columnModel
  change _ ≤ (Y:ℝ)*(AdaptiveD9IntegratedMarker.harmonic Z Y i e+
    productWord (fractionWord (Y-U) Y) w:ℕ)
  rw [Nat.cast_add,mul_add]
  exact add_le_add term (scaled.trans cap)

theorem column_lower_wide (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    {Z : ℕ} (bank : AdaptiveD9CompactMarkerBank.AtCutoff.Bank Z)
    (anchor h Y i : ℕ) (col : Column) (yp : 0<Y) (cut : Z≤Y) (inside : 4*(i+1)≤Y)
    (direct : ∀ r∈range col.modulusEnd, ∀ l q, (cell col r).method=.direct l q →
      (cell col r).density=0 ∨ WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -8) :
    columnModel power Z anchor i (AdaptiveD9CompactMarkerBank.AtCutoff.relativeWord bank col.level) col Y h ≤
      (Y:ℝ)*AdaptiveD9CompactMarkerBank.AtCutoff.bandMarkWordWith bank power (anchor+h) Y i col :=
  column_lower_wide_with_relative power tight Z _ anchor h Y i col yp cut inside direct

#print axioms markedCell_lower_wide
#print axioms column_lower_wide

end OppermannP2.BrunBudget
