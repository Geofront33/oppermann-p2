import OppermannP2.Analytic.AdaptiveD9CompactMarkerExtendedBank
import OppermannP2.Analytic.AdaptiveD9ResiduePower
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PackedPowers

/-! Check the stored D5–D7 power words using the certified residue table.
The spatial word and sieve profile are checked with the original conventions. -/

namespace OppermannP2.AdaptiveD9CompactMarkerBank.Extended

open BrunBudget
open AdaptiveD9RepricedCells (Valid methodPowers)
open WeightedFirstMarkedData (Column)
open WeightedMarkedCell (Method)
open VariableD9MarkerBanks (cell)
open private methodPowers_sound power_rebase from OppermannP2.Analytic.AdaptiveD9BandMarked

set_option Elab.async false

private theorem residue_sound (m : ℤ) : PowerWord m 32 (residuePower32 m) := by
  rw [residuePower32_eq_packed AdaptiveD9CompactBand2000Through2008.exponent_tape_checked]
  exact AdaptiveD9CompactBand2000Through2008.packedPower_certified m

private def PowersMatch (other expected : Powers) : Prop :=
  other.diagonal=expected.diagonal ∧ other.positive=expected.positive ∧
    other.negative=expected.negative ∧ other.lengthRatio=expected.lengthRatio

private instance (other expected : Powers) : Decidable (PowersMatch other expected) := by
  unfold PowersMatch
  infer_instance

private theorem PowersMatch.eq {other expected : Powers} (match_ : PowersMatch other expected) : other=expected := by
  cases other
  cases expected
  simpa only [PowersMatch,Powers.mk.injEq] using match_

private def FastValid (a i r : ℕ) : Method → Prop
  | .early => 43+2*(r+i)+2 ≤ 489
  | .direct lin quad =>
    let m := WeightedMarkedD5.exponentNumerator a i r
    lin=residuePower32 (m*4) ∧ quad=residuePower32 (m*8)
  | .completeModulus words => PowersMatch words (methodPowers residuePower32 r i r a)
  | .completePrime words => PowersMatch words (methodPowers residuePower32 i r i a)
  | .truncateModulus j words => j ≤ r ∧ PowersMatch words (methodPowers residuePower32 r i j a)
  | .truncatePrime j lag words =>
    1 ≤ j ∧ j ≤ i ∧ PowersMatch words (methodPowers residuePower32 i r j a) ∧ lag=residuePower32 (-(j:ℤ)*4)

private instance (a i r : ℕ) (shape : Method) : Decidable (FastValid a i r shape) := by
  cases shape <;> unfold FastValid <;> infer_instance

private theorem matched_powers_sound {p t j a : ℕ} {words : Powers}
    (checked : PowersMatch words (methodPowers residuePower32 p t j a)) : ValidPowers p t j a words := by
  rw [checked.eq]
  exact methodPowers_sound residue_sound p t j a

private theorem fastValid_sound {a i r : ℕ} {shape : Method} (checked : FastValid a i r shape) : Valid a i r shape := by
  cases shape with
  | early => exact checked
  | direct lin quad =>
    obtain ⟨linear,quadratic⟩ := checked
    unfold Valid
    rw [linear,quadratic]
    exact ⟨power_rebase residue_sound (d:=8) (k:=4) (by decide) (by decide) _,
      power_rebase residue_sound (d:=4) (k:=8) (by decide) (by decide) _⟩
  | completeModulus words => exact matched_powers_sound checked
  | completePrime words => exact matched_powers_sound checked
  | truncateModulus j words => exact ⟨checked.1,matched_powers_sound checked.2⟩
  | truncatePrime j lag words =>
    obtain ⟨positive,length,powers,lagEq⟩ := checked
    refine ⟨positive,length,matched_powers_sound powers,?_⟩
    rw [lagEq]
    exact power_rebase residue_sound (d:=8) (k:=4) (by decide) (by decide) _

def FastChecked {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Prop :=
  col.level < 1001 ∧ col.level ≤ 4*col.modulusEnd ∧ 2 ≤ col.modulusEnd ∧
  ∀ r : Fin col.modulusEnd,
    (cell col r).density=densityWord bank col r ∧ FastValid a i r (cell col r).method ∧
      (cell col r).method.word i r (cell col r).density=(cell col r).proposed

instance {Z : ℕ} (bank : Bank Z) (a i : ℕ) (col : Column) : Decidable (FastChecked bank a i col) := by
  unfold FastChecked
  infer_instance

theorem FastChecked.sound {Z : ℕ} {bank : Bank Z} {a i : ℕ} {col : Column}
    (checked : FastChecked bank a i col) : Checked bank a i col := by
  obtain ⟨fit,level,size,cells⟩ := checked
  exact ⟨fit,level,size,fun r => ⟨(cells r).1,fastValid_sound (cells r).2.1,(cells r).2.2⟩⟩

#print axioms FastChecked.sound

end OppermannP2.AdaptiveD9CompactMarkerBank.Extended
