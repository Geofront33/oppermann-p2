import OppermannP2.Analytic.AdaptiveD9BandAnalyticModel

/-! Clear and bound an entire analytic marked column using a common convex model. -/

namespace OppermannP2.BrunBudget

open Finset Real
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open AdaptiveD9RepricedCells (withPower)
open AdaptiveD9VariableMarked (normWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

def spatialSum (power : ℤ→ℕ) (Z a i : ℕ) (col : Column) : ℕ :=
  ∑ r∈range col.modulusEnd,
    productWord (normWord Z) ((withPower power a i r (cell col r).method).word i r (cell col r).density)

def spatialSumModel (power : ℤ→ℕ) (Z anchor i : ℕ) (col : Column) (t : ℝ) : ℝ :=
  ((normWord Z:ℝ)/unit)*∑ r∈range col.modulusEnd,
    markedCellModel power anchor i r (cell col r).density t (cell col r).method

def spatialSumSlack (power : ℤ→ℕ) (Z i : ℕ) (col : Column) : ℝ :=
  ∑ r∈range col.modulusEnd, (((normWord Z:ℝ)/unit)*
    markedCellSlack power i r (cell col r).density (cell col r).method+1)

theorem spatialSum_upper (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (Z anchor i h : ℕ) (col : Column) :
    (spatialSum power Z (anchor+h) i col:ℝ) ≤
      spatialSumModel power Z anchor i col h+spatialSumSlack power Z i col := by
  simp only [spatialSum,spatialSumModel,spatialSumSlack,Nat.cast_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r _
  let w := (withPower power (anchor+h) i r (cell col r).method).word i r (cell col r).density
  have a := markedCell_upper power tight anchor h i r (cell col r).density (cell col r).method
  have round := (ceilDiv_envelope (normWord Z*w) unit (by decide)).above
  push_cast at round
  have non : 0 ≤ (normWord Z:ℝ)/unit := by positivity
  have main := mul_le_mul_of_nonneg_left a non
  change (productWord (normWord Z) w:ℝ) ≤ _
  unfold productWord
  dsimp only [w] at round main ⊢
  linarith only [round,main]

def columnModel (power : ℤ→ℕ) (Z anchor i error : ℕ) (col : Column) (Y t : ℝ) : ℝ :=
  harmonicModel Z i error Y+(Y-((max Z (4*i):ℕ):ℝ))*spatialSumModel power Z anchor i col t

def columnSlack (power : ℤ→ℕ) (Z i error : ℕ) (col : Column) (Y : ℝ) : ℝ :=
  (Y-((max Z (4*i):ℕ):ℝ))*spatialSumSlack power Z i col+Y*(((unit+error:ℕ):ℝ)/unit+3)

/-- Decode the harmonic and rectangle pricing as a real column model. The
last cap bound is a size bound on a dimensionless spatial sum, and does not
require another power certificate. -/
theorem column_upper_with_relative (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (Z e : ℕ)
    (anchor h Y i : ℕ) (col : Column) (yp : 0 < Y) (cut : Z ≤ Y) (inside : 4*(i+1) ≤ Y)
    (space : spatialSum power Z (anchor+h) i col ≤ unit) :
    (Y:ℝ)*AdaptiveD9RepricedCells.bandWordWithRelative power Z e (anchor+h) Y i col ≤
      columnModel power Z anchor i e col Y h+columnSlack power Z i e col Y := by
  let w := spatialSum power Z (anchor+h) i col
  let U := max Z (4*i)
  have lower : U ≤ Y := by unfold U; omega
  have model := spatialSum_upper power tight Z anchor i h col
  have refl : WordEnvelope w (w:ℝ) 0 := ⟨Nat.cast_nonneg _,le_rfl,by simp⟩
  have cap := (refl.clear_cap (Y:=Y) (u:=U) yp).above
  have unitPos : (0:ℝ)<unit := by positivity
  have size : (w:ℝ)/unit ≤ 1 := (div_le_one unitPos).mpr (by exact_mod_cast space)
  have y0 : 0 ≤ (Y:ℝ) := Nat.cast_nonneg _
  have scaled := mul_le_mul_of_nonneg_left size y0
  have modelScaled := mul_le_mul_of_nonneg_left model (Nat.cast_nonneg (α:=ℝ) (Y-U))
  have harmonic := (harmonic_envelope (Z:=Z) (Y:=Y) (i:=i) (e:=e) yp inside).above
  simp only [Nat.cast_mul,Nat.cast_sub lower,mul_zero,zero_add,mul_add,mul_one] at cap modelScaled harmonic scaled
  unfold columnModel columnSlack
  change (Y:ℝ)*(AdaptiveD9IntegratedMarker.harmonic Z Y i e+
    productWord (fractionWord (Y-U) Y) w:ℕ) ≤ _
  dsimp only [w,U] at cap modelScaled harmonic scaled ⊢
  simp only [Nat.cast_add,mul_add] at cap modelScaled harmonic scaled ⊢
  linarith only [cap,modelScaled,harmonic,scaled]

theorem column_upper (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    {Z : ℕ} (bank : AdaptiveD9CompactMarkerBank.AtCutoff.Bank Z)
    (anchor h Y i : ℕ) (col : Column) (yp : 0 < Y) (cut : Z ≤ Y) (inside : 4*(i+1) ≤ Y)
    (space : spatialSum power Z (anchor+h) i col ≤ unit) :
    (Y:ℝ)*AdaptiveD9CompactMarkerBank.AtCutoff.bandMarkWordWith bank power (anchor+h) Y i col ≤
      columnModel power Z anchor i (AdaptiveD9CompactMarkerBank.AtCutoff.relativeWord bank col.level) col Y h+
        columnSlack power Z i (AdaptiveD9CompactMarkerBank.AtCutoff.relativeWord bank col.level) col Y :=
  column_upper_with_relative power tight Z _ anchor h Y i col yp cut inside space

private theorem sum_convex {ι : Type*} (terms : Finset ι) (f : ι→ℝ→ℝ)
    (each : ∀ i∈terms, ConvexOn ℝ (Set.Ici 0) (f i)) :
    ConvexOn ℝ (Set.Ici 0) (fun x => ∑ i∈terms, f i x) := by
  classical
  induction terms using Finset.induction_on with
  | empty => simpa only [sum_empty] using convexOn_const (0:ℝ) (convex_Ici (0:ℝ))
  | @insert i s outside ih =>
    have first := each i (mem_insert_self i s)
    have rest := ih (fun j hj => each j (mem_insert_of_mem hj))
    apply (first.add rest).congr
    intro x _
    simp only [sum_insert outside,Pi.add_apply]

theorem column_convex (power : ℤ→ℕ) (Z anchor i error : ℕ) (col : Column) {A B : ℝ}
    (bp : 0 ≤ B) (distance : ((max Z (4*i):ℕ):ℝ) ≤ A)
    (room : 2*B ≤ (3*log 2/32)*(A-((max Z (4*i):ℕ):ℝ))) :
    ConvexOn ℝ (Set.Ici 0) (fun t => columnModel power Z anchor i error col (A+B*t) t) := by
  let U : ℝ := ((max Z (4*i):ℕ):ℝ)
  let marked := fun r t => (A-U+B*t)*markedCellModel power anchor i r (cell col r).density t (cell col r).method
  have parts : ConvexOn ℝ (Set.Ici 0) (fun t => ∑ r∈range col.modulusEnd, marked r t) :=
    sum_convex _ _ (fun r _ => markedCell_weighted_convex power anchor i r (cell col r).density
      (cell col r).method (sub_nonneg.mpr distance) bp room)
  have norm : 0 ≤ (normWord Z:ℝ)/unit := by positivity
  have harmonic := convex_harmonic_affine Z i error A B
  apply (harmonic.add (parts.smul norm)).congr
  intro t _
  simp only [Pi.add_apply,smul_eq_mul,columnModel,spatialSumModel,marked,←mul_sum]
  rw [show A+B*t-U=A-U+B*t by ring]
  ring

#print axioms spatialSum_upper
#print axioms column_upper
#print axioms column_convex

end
end OppermannP2.BrunBudget
